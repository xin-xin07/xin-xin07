/*
 * 雅迪 App 签到脚本（Loon）v4.3 正式版（通知逐行排版：账号/ID/日期/连续天数/积分/明日奖励）
 *
 * 逆向结论（来自雅迪 H5 前端 JS chunk-common）：
 *   - gatewaySign = AES-128-ECB 加密 "gatewayTimestamp={ts}&json={params}"
 *     后取 Base64，密钥为前端内置 prod secret
 *   - 请求参数不走 query/body，全部封在 gatewaySign 的 json 里
 *   - 响应同样是 AES-128-ECB 加密串（URL 编码的 Base64），
 *     解密后 JSON 的 code="000000" 才是业务成功
 *   - v1/v2 失败原因：刷新了 gatewayTimestamp 却沿用旧 gatewaySign，
 *     两者对不上被网关拒绝（HTTP 仍回 200）
 *
 * v4：每次执行现算签名、解密响应校验 code，并查积分/签到天数确认。
 * 抓取模式只保存 Authorization/Cookie/UA，打开签到页自动刷新。
 */

const HOST = "https://tspapph5.yadeaiot.com.cn";
const API = "/prod-wg/api/app/userappruleinfo";
const APP_ID = "cfb00038ddac4c9ebc85821694bbd3fa";
const SECRET = "RFC1J02e116b45a0";
const STORE_KEY = "yadea_signin_auth";

// ---------------- AES-128-ECB（纯 JS 实现） ----------------
function gfMul(a, b) {
  let r = 0;
  while (b) {
    if (b & 1) r ^= a;
    a = (a << 1) ^ (a & 0x80 ? 0x11b : 0);
    b >>= 1;
  }
  return r & 0xff;
}
const SBOX = [], INV_SBOX = [];
for (let i = 0; i < 256; i++) {
  let inv = 0;
  if (i !== 0) {
    inv = 1;
    for (let e = 0; e < 254; e++) inv = gfMul(inv, i); // i^254 = i^-1
  }
  const rot = (x, n) => ((x << n) | (x >> (8 - n))) & 0xff;
  const s = (inv ^ rot(inv, 1) ^ rot(inv, 2) ^ rot(inv, 3) ^ rot(inv, 4) ^ 0x63) & 0xff;
  SBOX[i] = s;
  INV_SBOX[s] = i;
}
const RCON = [0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80,0x1b,0x36];

function expandKey(key) {
  const w = key.slice();
  for (let i = 4; i < 44; i++) {
    let t = w.slice((i - 1) * 4, i * 4);
    if (i % 4 === 0) {
      t = [SBOX[t[1]] ^ RCON[i / 4 - 1], SBOX[t[2]], SBOX[t[3]], SBOX[t[0]]];
    }
    for (let j = 0; j < 4; j++) w.push(w[(i - 4) * 4 + j] ^ t[j]);
  }
  return w;
}
function addRoundKey(s, w, round) {
  for (let i = 0; i < 16; i++) s[i] ^= w[round * 16 + i];
}
function subBytes(s, box) { for (let i = 0; i < 16; i++) s[i] = box[s[i]]; }
function shiftRows(s) {
  const t = s.slice();
  for (let r = 0; r < 4; r++)
    for (let c = 0; c < 4; c++) s[c * 4 + r] = t[((c + r) % 4) * 4 + r];
}
function invShiftRows(s) {
  const t = s.slice();
  for (let r = 0; r < 4; r++)
    for (let c = 0; c < 4; c++) s[c * 4 + r] = t[((c - r + 4) % 4) * 4 + r];
}
function mixColumns(s) {
  for (let c = 0; c < 4; c++) {
    const i = c * 4, a = s.slice(i, i + 4);
    s[i]     = gfMul(a[0],2) ^ gfMul(a[1],3) ^ a[2] ^ a[3];
    s[i + 1] = a[0] ^ gfMul(a[1],2) ^ gfMul(a[2],3) ^ a[3];
    s[i + 2] = a[0] ^ a[1] ^ gfMul(a[2],2) ^ gfMul(a[3],3);
    s[i + 3] = gfMul(a[0],3) ^ a[1] ^ a[2] ^ gfMul(a[3],2);
  }
}
function invMixColumns(s) {
  for (let c = 0; c < 4; c++) {
    const i = c * 4, a = s.slice(i, i + 4);
    s[i]     = gfMul(a[0],14) ^ gfMul(a[1],11) ^ gfMul(a[2],13) ^ gfMul(a[3],9);
    s[i + 1] = gfMul(a[0],9) ^ gfMul(a[1],14) ^ gfMul(a[2],11) ^ gfMul(a[3],13);
    s[i + 2] = gfMul(a[0],13) ^ gfMul(a[1],9) ^ gfMul(a[2],14) ^ gfMul(a[3],11);
    s[i + 3] = gfMul(a[0],11) ^ gfMul(a[1],13) ^ gfMul(a[2],9) ^ gfMul(a[3],14);
  }
}
function aesBlock(block, w, encrypt) {
  const s = block.slice();
  if (encrypt) {
    addRoundKey(s, w, 0);
    for (let round = 1; round < 10; round++) {
      subBytes(s, SBOX); shiftRows(s); mixColumns(s); addRoundKey(s, w, round);
    }
    subBytes(s, SBOX); shiftRows(s); addRoundKey(s, w, 10);
  } else {
    addRoundKey(s, w, 10);
    for (let round = 9; round >= 1; round--) {
      invShiftRows(s); subBytes(s, INV_SBOX); addRoundKey(s, w, round); invMixColumns(s);
    }
    invShiftRows(s); subBytes(s, INV_SBOX); addRoundKey(s, w, 0);
  }
  return s;
}
const KEY_BYTES = [];
for (let i = 0; i < 16; i++) KEY_BYTES.push(SECRET.charCodeAt(i));
const ROUND_KEYS = expandKey(KEY_BYTES);

function utf8Bytes(str) {
  const bytes = [];
  for (let i = 0; i < str.length; i++) {
    let c = str.charCodeAt(i);
    if (c < 0x80) bytes.push(c);
    else if (c < 0x800) bytes.push(0xc0 | (c >> 6), 0x80 | (c & 0x3f));
    else bytes.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 0x3f), 0x80 | (c & 0x3f));
  }
  return bytes;
}
function utf8String(bytes) {
  let str = "";
  for (let i = 0; i < bytes.length;) {
    const b = bytes[i];
    if (b < 0x80) { str += String.fromCharCode(b); i += 1; }
    else if ((b & 0xe0) === 0xc0) { str += String.fromCharCode(((b & 0x1f) << 6) | (bytes[i+1] & 0x3f)); i += 2; }
    else { str += String.fromCharCode(((b & 0x0f) << 12) | ((bytes[i+1] & 0x3f) << 6) | (bytes[i+2] & 0x3f)); i += 3; }
  }
  return str;
}
const B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
function b64Encode(bytes) {
  let out = "";
  for (let i = 0; i < bytes.length; i += 3) {
    const a = bytes[i], b = bytes[i + 1], c = bytes[i + 2];
    out += B64[a >> 2] + B64[((a & 3) << 4) | (b >> 4)];
    out += b === undefined ? "=" : B64[((b & 15) << 2) | (c >> 6)];
    out += c === undefined ? "=" : B64[c & 63];
  }
  return out;
}
function b64Decode(str) {
  const bytes = [];
  let buf = 0, bits = 0;
  for (const ch of str) {
    const v = B64.indexOf(ch);
    if (v < 0) continue;
    buf = (buf << 6) | v; bits += 6;
    if (bits >= 8) { bits -= 8; bytes.push((buf >> bits) & 0xff); }
  }
  return bytes;
}
function aesEncryptB64(plain) {
  const bytes = utf8Bytes(plain);
  const pad = 16 - (bytes.length % 16);
  for (let i = 0; i < pad; i++) bytes.push(pad);
  const out = [];
  for (let i = 0; i < bytes.length; i += 16)
    out.push.apply(out, aesBlock(bytes.slice(i, i + 16), ROUND_KEYS, true));
  return b64Encode(out);
}
function aesDecryptB64(b64) {
  const bytes = b64Decode(b64);
  const out = [];
  for (let i = 0; i < bytes.length; i += 16)
    out.push.apply(out, aesBlock(bytes.slice(i, i + 16), ROUND_KEYS, false));
  if (out.length && out[out.length - 1] <= 16) out.length -= out[out.length - 1];
  return utf8String(out);
}

// ---------------- 业务逻辑 ----------------
function notify(title, subtitle, body) {
  $notification.post(title, subtitle || "", body || "");
}
function gatewaySign(ts, params) {
  return aesEncryptB64("gatewayTimestamp=" + ts + "&json=" + JSON.stringify(params || {}));
}
function decryptText(data) {
  try {
    return aesDecryptB64(decodeURIComponent(String(data || "").trim()));
  } catch (e) {
    return null;
  }
}
function decryptResponse(data) {
  try {
    return JSON.parse(decryptText(data));
  } catch (e) {
    return null;
  }
}

if (typeof $request !== "undefined" && $request && $request.headers) {
  // 抓取模式：保存 Authorization / Cookie / UA
  const pick = {};
  for (const k of Object.keys($request.headers)) {
    const lk = k.toLowerCase();
    if (["authorization", "cookie", "user-agent"].includes(lk)) pick[lk] = $request.headers[k];
  }
  if (pick.authorization) {
    let old = null;
    try { old = JSON.parse($persistentStore.read(STORE_KEY) || "null"); } catch (e) {}
    $persistentStore.write(JSON.stringify(Object.assign({}, old || {}, pick)), STORE_KEY);
    if (!old) notify("雅迪签到", "登录态已抓取", "v4 每天 00:05 自动签到并校验积分");
    console.log("[雅迪签到v4] 登录态已更新");
  }
  $done({});
} else if (typeof $httpClient !== "undefined") {
  // 定时/手动模式
  let auth = null;
  try { auth = JSON.parse($persistentStore.read(STORE_KEY) || "null"); } catch (e) {}
  if (!auth || !auth.authorization) {
    notify("雅迪签到", "未抓取登录态", "先打开雅迪 App 进入签到页抓取一次");
    $done();
  } else {
    let tsOffset = 0;
    const call = (method, path, params) =>
      new Promise((resolve) => {
        const ts = Date.now() + tsOffset;
        const headers = {
          "accept": "application/json, text/plain, */*",
          "content-type": "x-www-form-urlencoded;charset=utf-8",
          "origin": HOST,
          "referer": HOST + "/",
          "authorization": auth.authorization,
          "gatewayappid": APP_ID,
          "gatewaytimestamp": String(ts),
          "gatewaysign": gatewaySign(ts, params),
        };
        if (auth.cookie) headers["cookie"] = auth.cookie;
        if (auth["user-agent"]) headers["user-agent"] = auth["user-agent"];
        const opts = { url: HOST + API + path, headers: headers };
        if (method === "post") opts.body = "";
        $httpClient[method](opts, (err, resp, data) => {
          const text = decryptText(data);
          let json = null;
          try { json = JSON.parse(text); } catch (e) {}
          resolve({ err, status: resp && resp.status, json: json, text: text });
        });
      });

    const pad = (n) => (n < 10 ? "0" : "") + n;
    const fmtDate = (dt) => dt.getFullYear() + "-" + pad(dt.getMonth() + 1) + "-" + pad(dt.getDate());
    const fmtDateTime = (dt) => fmtDate(dt) + " " + pad(dt.getHours()) + ":" + pad(dt.getMinutes()) + ":" + pad(dt.getSeconds());
    const WEEK = ["周日", "周一", "周二", "周三", "周四", "周五", "周六"];

    (async () => {
      try {
        const now = new Date();
        const todayStr = fmtDate(now);
        const tomorrowStr = fmtDate(new Date(now.getTime() + 86400000));

        // 签到前查一次积分，用于算今日实际到账
        const before = await call("post", "/queryuserappruleinfobyuserid", {});
        const beforeData = before.json && before.json.data;

        let sign = await call("get", "/addsigninbyuseridNew", {});
        // code 405 = 服务器时间校准，按返回 timestamp 修正后重试一次
        if (sign.json && sign.json.code === "405" && sign.json.timestamp) {
          tsOffset = Number(sign.json.timestamp) - Date.now();
          console.log("[雅迪签到v4] 时间校准 offset=" + tsOffset);
          sign = await call("get", "/addsigninbyuseridNew", {});
        }
        const code = sign.json && sign.json.code;
        const msg = sign.json && sign.json.msg;
        console.log("[雅迪签到v4] 签到 code=" + code + " msg=" + msg +
          " data=" + (sign.json && sign.json.data));

        // 签到后查积分 + 签到日历（今日/明日奖励）
        const info = await call("post", "/queryuserappruleinfobyuserid", {});
        const d = info.json && info.json.data;
        const list = await call("post", "/getsigninlistNew", { queryTime: fmtDateTime(new Date()) });
        const entries = (list.json && Array.isArray(list.json.data)) ? list.json.data : [];
        const todayEntry = entries.find((e) => e.date === todayStr);
        const tomorrowEntry = entries.find((e) => e.date === tomorrowStr);

        const signed = d && d.isSignin === 0;
        const gained = (beforeData && d && typeof d.integral === "number" && typeof beforeData.integral === "number")
          ? d.integral - beforeData.integral : null;

        const detailLines = [];
        if (d && (d.nickName || d.userId)) {
          // userId 是 19 位大整数，JSON.parse 会丢精度，从解密原文正则提取保真
          const idMatch = info.text && info.text.match(/"userId"\s*:\s*"?(\d+)"?/);
          const userIdStr = idMatch ? idMatch[1] : String(d.userId || "");
          detailLines.push("👤 账号：" + (d.nickName || "-"));
          if (userIdStr) detailLines.push("🆔 ID：" + userIdStr);
        }
        detailLines.push("📅 日期：" + todayStr + " " + WEEK[now.getDay()]);
        if (d) detailLines.push("🔥 连续签到：" + d.signinDay + " 天");
        if (d) {
          let line = "💰 总积分：" + d.integral;
          if (gained !== null && gained > 0) line += "（今日 +" + gained + "）";
          else if (signed && todayEntry) line += "（今日奖励 " + todayEntry.integral + " 分已领取）";
          detailLines.push(line);
        }
        if (tomorrowEntry) detailLines.push("🎁 明日奖励：" + tomorrowEntry.integral + " 分");
        const detail = detailLines.join("\n");
        console.log("[雅迪签到v4]\n" + detail);

        if (code === "000000" && signed) {
          notify("雅迪签到", "✅ 签到成功" + (gained > 0 ? " +" + gained + " 分" : ""), detail);
        } else if (signed) {
          // code=120168 已签到等情况：今日已签，不重复计分
          notify("雅迪签到", "ℹ️ 今日已签到", detail);
        } else {
          const hint = !sign.json ? "响应解密失败，检查网络或重新抓取登录态"
            : code === "405" ? "服务器时间校准后仍失败，稍后重试"
            : "可能登录态过期，打开雅迪 App 签到页刷新后重试";
          notify("雅迪签到", "❌ 签到失败",
            "code=" + code + " msg=" + msg + "\n" + detail + "\n👉 " + hint);
        }
      } catch (e) {
        notify("雅迪签到", "❌ 脚本异常", String(e) + "\n👉 截图脚本日志发我排查");
      }
      $done();
    })();
  }
}

if (typeof module !== "undefined" && module.exports) {
  module.exports = { aesEncryptB64, aesDecryptB64, gatewaySign, decryptResponse, aesBlock, expandKey };
}
