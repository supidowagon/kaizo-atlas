(function(){
'use strict';
var script=document.currentScript;
var ROOT=new URL('.',script.src).href;
// build id this loader was published with (enc-loader.js?v=<id> in every shell page); enc-meta.json says which build is current
var MYV=(/[?&]v=([A-Za-z0-9]+)/.exec(script.src)||[])[1]||'';
// The shell page (written by encrypt_site.mjs) also carries data-s (the site salt) and data-pre (the shared files this page needs: style, scripts).
// With both, the page, its shared files and enc-meta.json are all requested at the same moment instead of one after the other; the answers are only
// used when enc-meta.json then confirms the same build and salt, otherwise the usual update path runs.
var SALT0=script.getAttribute('data-s')||'';
var PRE=(script.getAttribute('data-pre')||'').split(' ').filter(function(x){return x});
var KEYNAME='kzAtlasKey';
var TE=new TextEncoder(),TD=new TextDecoder();
var meta=null,key=null;
// perf probe: on only when sessionStorage kzPerf is 1 (set by build-f/perf_measure.mjs); one storage read otherwise
var PERF=sget0('kzPerf')==='1',PS=PERF?(window.__kzPerf={dec:[],gz:[],marks:{},fetches:0}):null;
function sget0(k){try{return window.sessionStorage.getItem(k)}catch(e){return null}}
function pm(n){if(PERF){PS.marks[n]=performance.now();PS['n_'+n]=PS.dec.length;PS['f_'+n]=PS.fetches;try{performance.mark('kz:'+n)}catch(e){}}}
var TYPES={png:'image/png',jpg:'image/jpeg',jpeg:'image/jpeg',gif:'image/gif',webp:'image/webp',svg:'image/svg+xml'};
// text files are stored gzip-compressed (then encrypted) under the name of 'z/'+path; pictures and tiles are already compressed and keep their own name
var ZEXT={html:1,js:1,css:1,json:1,svg:1,txt:1};
var BLANK='data:image/gif;base64,R0lGODlhAQABAAAAACH5BAEKAAEALAAAAAABAAEAAAICTAEAOw==';

function b64d(s){var b=atob(s),a=new Uint8Array(b.length);for(var i=0;i<b.length;i++)a[i]=b.charCodeAt(i);return a}
function b64e(u){var s='';for(var i=0;i<u.length;i++)s+=String.fromCharCode(u[i]);return btoa(s)}
function hex(buf){var u=new Uint8Array(buf),s='';for(var i=0;i<u.length;i++)s+=(u[i]<16?'0':'')+u[i].toString(16);return s}
function sget(kind,k){try{return window[kind].getItem(k)}catch(e){return null}}
function sset(kind,k,v){try{window[kind].setItem(k,v)}catch(e){}}
function sdel(kind,k){try{window[kind].removeItem(k)}catch(e){}}
function ext(p){var m=/\.([A-Za-z0-9]+)$/.exec(p);return m?m[1].toLowerCase():''}
function tick(){return new Promise(function(r){setTimeout(r,40)})}
// Mixed versions (an old cached shell, loader or page next to new ones) must never leave a broken page: fetch the shell page, the
// loader, the style and enc-meta.json again bypassing the HTTP cache, then reload. Used by the update button.
function hardReload(){
 var us=[location.href.split('#')[0],ROOT+'enc-loader.js',ROOT+'enc-style.css',ROOT+'enc-meta.json'],n=us.length,fired=false;
 var go=function(){if(fired)return;fired=true;location.reload()};
 var done=function(){if(--n<=0)go()};
 us.forEach(function(u){try{fetch(u,{cache:'reload'}).then(done,done)}catch(e){done()}});
 setTimeout(go,6000);
}

function pathOf(href){
 var u;try{u=new URL(href,location.href)}catch(e){return null}
 u.hash='';u.search='';
 var h=u.href;
 if(h.indexOf(ROOT)!==0)return null;
 var p;try{p=decodeURIComponent(h.slice(ROOT.length))}catch(e){return null}
 if(p===''||p.charAt(p.length-1)==='/')p+='index.html';
 else if(p.split('/').pop().indexOf('.')<0)p+='.html';
 return p;
}

/*INFLATE*/
// Fallback for browsers without DecompressionStream: gzip header, then a plain DEFLATE decoder (RFC 1951, after the public-domain "puff" design).
var LBASE=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],LEXT=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
var DBASE=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],DEXT=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
var CLORD=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
function hbuild(lens,n){
 var count=new Uint16Array(16),symbol=new Uint16Array(n),offs=new Uint16Array(16),i;
 for(i=0;i<n;i++)count[lens[i]]++;
 for(i=1;i<15;i++)offs[i+1]=offs[i]+count[i];
 for(i=0;i<n;i++)if(lens[i])symbol[offs[lens[i]]++]=i;
 return {count:count,symbol:symbol};
}
function inflateGz(src){
 var pos=10,flg=src[3];
 if(src[0]!==31||src[1]!==139)throw new Error('not gzip');
 if(flg&4){pos+=2+src[pos]+(src[pos+1]<<8)}
 if(flg&8){while(src[pos++]){}}
 if(flg&16){while(src[pos++]){}}
 if(flg&2)pos+=2;
 var bitBuf=0,bitCnt=0,out=new Uint8Array(Math.max(1024,src.length*5)),op=0;
 function bits(n){
  while(bitCnt<n){bitBuf|=src[pos++]<<bitCnt;bitCnt+=8}
  var v=bitBuf&((1<<n)-1);bitBuf>>>=n;bitCnt-=n;return v;
 }
 function room(n){
  if(op+n<=out.length)return;
  var m=new Uint8Array(Math.max(out.length*2,op+n));m.set(out.subarray(0,op));out=m;
 }
 function sym(h){
  var code=0,first=0,index=0;
  for(var len=1;len<16;len++){
   code|=bits(1);
   var c=h.count[len];
   if(code-c<first)return h.symbol[index+(code-first)];
   index+=c;first+=c;first<<=1;code<<=1;
  }
  throw new Error('bad code');
 }
 var fl=null,fd=null;
 function codes(lh,dh){
  for(;;){
   var s=sym(lh);
   if(s<256){room(1);out[op++]=s}
   else if(s===256)return;
   else{
    s-=257;if(s>=29)throw new Error('bad length');
    var len=LBASE[s]+bits(LEXT[s]),d=sym(dh);
    var dist=DBASE[d]+bits(DEXT[d]);
    if(dist>op)throw new Error('bad distance');
    room(len);
    for(var k=0;k<len;k++){out[op]=out[op-dist];op++}
   }
  }
 }
 var last;
 do{
  last=bits(1);
  var type=bits(2);
  if(type===0){
   bitBuf=0;bitCnt=0;
   var n=src[pos]|(src[pos+1]<<8);pos+=4;
   room(n);out.set(src.subarray(pos,pos+n),op);op+=n;pos+=n;
  }else if(type===1){
   if(!fl){
    var l=new Uint8Array(288),i;
    for(i=0;i<144;i++)l[i]=8;for(;i<256;i++)l[i]=9;for(;i<280;i++)l[i]=7;for(;i<288;i++)l[i]=8;
    fl=hbuild(l,288);
    var dl=new Uint8Array(30);for(i=0;i<30;i++)dl[i]=5;
    fd=hbuild(dl,30);
   }
   codes(fl,fd);
  }else if(type===2){
   var nlen=bits(5)+257,ndist=bits(5)+1,ncode=bits(4)+4,lens=new Uint8Array(320),j;
   for(j=0;j<ncode;j++)lens[CLORD[j]]=bits(3);
   var ch=hbuild(lens.subarray(0,19),19);
   var idx=0;
   lens=new Uint8Array(320);
   while(idx<nlen+ndist){
    var sy=sym(ch);
    if(sy<16)lens[idx++]=sy;
    else{
     var prev=0,rep;
     if(sy===16){prev=lens[idx-1];rep=3+bits(2)}
     else if(sy===17)rep=3+bits(3);
     else rep=11+bits(7);
     while(rep--)lens[idx++]=prev;
    }
   }
   codes(hbuild(lens.subarray(0,nlen),nlen),hbuild(lens.subarray(nlen,nlen+ndist),ndist));
  }else throw new Error('bad block');
 }while(!last);
 return out.subarray(0,op);
}
/*END-INFLATE*/
async function gunzip(u8){
 if(typeof DecompressionStream==='function'&&typeof Blob==='function'&&typeof Response==='function'){
  try{return new Uint8Array(await new Response(new Blob([u8]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer())}catch(e){}
 }
 return inflateGz(u8);
}

function curSalt(){return meta?meta.salt:SALT0}
function curVer(){return meta?meta.b:MYV}
function zpath(path){return ZEXT[ext(path)]?'z/'+path:path}
async function fileUrl(path){
 var h=await crypto.subtle.digest('SHA-256',TE.encode(curSalt()+':'+zpath(path)));
 var v=curVer();
 return ROOT+'e/'+hex(h).slice(0,32)+'.bin'+(v?'?v='+v:'');
}
async function decryptBytes(k,buf){
 var u=new Uint8Array(buf);
 if(!PERF)return crypto.subtle.decrypt({name:'AES-GCM',iv:u.subarray(0,12)},k,u.subarray(12));
 var t=performance.now(),r=await crypto.subtle.decrypt({name:'AES-GCM',iv:u.subarray(0,12)},k,u.subarray(12));
 PS.dec.push([performance.now()-t,u.length]);return r;
}
// ciphertext of a file, requested once at a time (the answer is dropped when it has been used)
var rawJobs={};
function rawFetch(path){
 if(rawJobs[path])return rawJobs[path];
 var p=rawJobs[path]=(async function(){
  if(PERF){PS.fetches++}
  var r=await fetch(await fileUrl(path));
  if(!r.ok){if(PERF)(PS.fail=PS.fail||[]).push(path);throw new Error('missing '+r.status)}
  return r.arrayBuffer();
 })();
 p.then(null,function(){if(rawJobs[path]===p)delete rawJobs[path]});
 return p;
}
async function fetchPlain(path){
 var buf;
 try{buf=await rawFetch(path)}catch(e){buf=await rawFetch(path)}
 delete rawJobs[path];
 var plain=await decryptBytes(key,buf);
 if(!ZEXT[ext(path)])return plain;
 if(!PERF)return gunzip(new Uint8Array(plain));
 var t=performance.now(),g=await gunzip(new Uint8Array(plain));
 PS.gz.push([performance.now()-t,g.length]);return g;
}
async function fetchText(path){return TD.decode(await fetchPlain(path))}
// start the page and its shared files at once (before enc-meta.json has answered)
function startEarly(){
 if(!SALT0||!MYV)return;
 var p=pathOf(location.href);
 if(!p)return;
 [p].concat(PRE).forEach(function(q){rawFetch(q).then(null,function(){})});
}

// on-demand decryption for the map component (build-f kzmap): window.kzUrl(href) -> Promise of a blob URL.
// At most KZ_MAXC fetch+decrypt jobs run at once; results are cached by path; only tiles ("tiles/...") are evicted (oldest first,
// at most KZ_MAXKEEP kept, evicted blob URLs revoked); everything else stays for the visit.
var kzCache={},kzTileOrder=[],kzQ=[],kzBusy=0,KZ_MAXC=6,KZ_MAXKEEP=400;
function kzPump(){
 while(kzBusy<KZ_MAXC&&kzQ.length){
  var j=kzQ.shift();kzBusy++;
  (function(j){
   fetchPlain(j.p).then(function(b){var u=blobUrl(b,j.p);var e=kzCache[j.p];if(e)e.url=u;j.res(u)},function(err){delete kzCache[j.p];j.rej(err)})
    .then(function(){kzBusy--;kzPump()});
  })(j);
 }
}
function kzUrl(href){
 var p=pathOf(href);
 if(!p)return Promise.reject(new Error('bad path'));
 if(kzCache[p])return kzCache[p].pr;
 var e={pr:null,url:null};
 e.pr=new Promise(function(res,rej){kzQ.push({p:p,res:res,rej:rej});kzPump()});
 kzCache[p]=e;
 if(p.indexOf('tiles/')===0){
  kzTileOrder.push(p);
  while(kzTileOrder.length>KZ_MAXKEEP){
   var old=kzTileOrder.shift(),oe=kzCache[old];delete kzCache[old];
   if(oe&&oe.url){try{URL.revokeObjectURL(oe.url)}catch(x){}}
  }
 }
 return e.pr;
}
window.kzUrl=kzUrl;
// window.kzBlob(href, priority) -> {promise: Promise of a Blob, cancel(), started}: the same fetch+decrypt, but with a priority (lowest
// number first), jobs that can be cancelled before they start, and no object URL (the world map draws tiles from decoded bitmaps and
// asks for exactly the tiles near the screen; a tile that has scrolled away before its turn is cancelled). Used for tiles, page pictures.
var tq=[],tBusy=0,T_MAXC=10;
function tPump(){
 while(tBusy<T_MAXC&&tq.length){
  var j=tq.shift();
  if(j.dead)continue;
  j.started=true;tBusy++;
  (function(j){
   fetchPlain(j.p).then(function(b){j.res(new Blob([b],{type:TYPES[ext(j.p)]||'application/octet-stream'}))},function(err){j.rej(err)})
    .then(function(){tBusy--;tPump()});
  })(j);
 }
}
function kzBlob(href,prio){
 var j={p:pathOf(href),prio:prio||0,dead:false,started:false,res:null,rej:null,promise:null};
 j.promise=new Promise(function(res,rej){j.res=res;j.rej=rej});
 if(!j.p){j.dead=true;j.rej(new Error('bad path'));j.cancel=function(){};return j}
 j.cancel=function(){
  if(j.started||j.dead)return;
  j.dead=true;var i=tq.indexOf(j);if(i>=0)tq.splice(i,1);
  j.rej(new Error('cancelled'));
 };
 var k=tq.length;while(k>0&&tq[k-1].prio>j.prio)k--;
 tq.splice(k,0,j);
 tPump();
 return j;
}
window.kzBlob=kzBlob;

async function deriveKey(pw){
 pm('derive-start');
 var base=await crypto.subtle.importKey('raw',TE.encode(pw),'PBKDF2',false,['deriveKey']);
 return crypto.subtle.deriveKey({name:'PBKDF2',salt:b64d(meta.salt),iterations:meta.iterations,hash:'SHA-256'},base,{name:'AES-GCM',length:256},true,['decrypt']);
}
async function importRaw(raw){return crypto.subtle.importKey('raw',raw,{name:'AES-GCM',length:256},true,['decrypt'])}
async function checkKey(k){
 var t=TD.decode(await decryptBytes(k,b64d(meta.check)));
 if(t!=='kaizo-ok')throw new Error('bad check');
}
function forget(){sdel('sessionStorage',KEYNAME);sdel('localStorage',KEYNAME)}
// The key is derived from the password once (PBKDF2, 600,000 rounds) when the password is typed; the raw key is kept in sessionStorage for the
// visit (and in localStorage when "Remember" is ticked) and only imported on later pages, which takes well under a millisecond.
async function storedKey(){
 var kinds=['sessionStorage','localStorage'];
 for(var i=0;i<kinds.length;i++){
  var raw=sget(kinds[i],KEYNAME);if(!raw)continue;
  try{var o=JSON.parse(raw);if(o.s!==meta.salt){sdel(kinds[i],KEYNAME);continue}
   var k=await importRaw(b64d(o.k));await checkKey(k);
   if(i===1)sset('sessionStorage',KEYNAME,raw);
   return k}catch(e){sdel(kinds[i],KEYNAME)}
 }
 return null;
}

function el(tag,attrs,text){
 var e=document.createElement(tag);
 if(attrs)for(var k in attrs)e.setAttribute(k,attrs[k]);
 if(text!=null)e.textContent=text;return e;
}
function resetBody(){
 while(document.body.firstChild)document.body.removeChild(document.body.firstChild);
}
function askPassword(note){
 return new Promise(function(resolve){
  resetBody();
  var box=el('main',{'class':'kz-enc-box'});
  box.appendChild(el('h1',null,'Kaizo Atlas'));
  var form=el('form',{autocomplete:'on'});
  form.appendChild(el('label',{'for':'kz-pw'},'Password'));
  var pw=el('input',{type:'password',id:'kz-pw',name:'password',autocomplete:'current-password',required:'required'});
  form.appendChild(pw);
  var chkLabel=el('label',{'class':'kz-chk'});
  var chk=el('input',{type:'checkbox',id:'kz-rem'});
  chkLabel.appendChild(chk);chkLabel.appendChild(document.createTextNode('Remember on this device'));
  form.appendChild(chkLabel);
  var btn=el('button',{type:'submit'},'Unlock');
  form.appendChild(btn);
  var msg=el('p',{'class':'kz-enc-msg',role:'status','aria-live':'polite'},note||'');
  form.appendChild(msg);
  box.appendChild(form);document.body.appendChild(box);
  pw.focus();
  form.addEventListener('submit',async function(ev){
   ev.preventDefault();
   if(btn.disabled)return;
   btn.disabled=true;pw.disabled=true;
   msg.className='kz-enc-msg';msg.textContent='Unlocking...';
   await tick();
   var k=null;
   try{k=await deriveKey(pw.value);await checkKey(k);pm('derive-end')}catch(e){k=null}
   if(!k){
    btn.disabled=false;pw.disabled=false;
    msg.className='kz-enc-msg kz-err';msg.textContent='Wrong password. Please try again.';
    pw.focus();pw.select();return;
   }
   try{
    var raw=JSON.stringify({s:meta.salt,k:b64e(new Uint8Array(await crypto.subtle.exportKey('raw',k)))});
    sset('sessionStorage',KEYNAME,raw);
    if(chk.checked)sset('localStorage',KEYNAME,raw);
   }catch(e){}
   resolve(k);
  });
 });
}
function showUpdate(){
 resetBody();
 var box=el('main',{'class':'kz-enc-box'});
 var b=el('button',{type:'button','class':'kz-enc-update','data-test':'stale-reload'},'This page was updated. Tap here to reload.');
 b.addEventListener('click',function(){b.disabled=true;b.textContent='Reloading...';hardReload()});
 box.appendChild(b);document.body.appendChild(box);
}
function showStatus(text){
 resetBody();
 var box=el('main',{'class':'kz-enc-box'});
 box.appendChild(el('p',{role:'status','aria-live':'polite'},text));
 document.body.appendChild(box);
}

function blobUrl(bytes,path){return URL.createObjectURL(new Blob([bytes],{type:TYPES[ext(path)]||'application/octet-stream'}))}

async function showPage(){
 var path=pathOf(location.href);
 if(!path)throw new Error('bad path');
 var html=await fetchText(path);pm('html');
 var doc=new DOMParser().parseFromString(html,'text/html');pm('parsed');
 // stylesheets become inline style elements, external scripts inline scripts (so ITEMS exists before app.js runs);
 // all of them are fetched and decrypted at the same time, then put in place in document order
 var links=Array.prototype.slice.call(doc.querySelectorAll('link[rel~="stylesheet"][href]'));
 var ss=Array.prototype.slice.call(doc.querySelectorAll('script[src]'));
 var lj=links.map(function(l){var lp=pathOf(l.getAttribute('href'));return lp?fetchText(lp):null});
 var sj=ss.map(function(s){var sp=pathOf(s.getAttribute('src'));return sp?fetchText(sp):null});
 for(var i=0;i<links.length;i++){
  if(!lj[i])continue;
  var st=doc.createElement('style');st.textContent=await lj[i];
  links[i].parentNode.replaceChild(st,links[i]);
 }
 for(var j=0;j<ss.length;j++){
  if(!sj[j])continue;
  ss[j].textContent=await sj[j];ss[j].removeAttribute('src');
 }
 // images: every <img src> is replaced by a blank placeholder and decrypted after the page is shown;
 // images marked data-kz-eager (the map picture and its marker sprites) at once, the others when they come near the screen
 Array.prototype.slice.call(doc.querySelectorAll('img[src]')).forEach(function(im){
  var ip=pathOf(im.getAttribute('src'));
  if(!ip)return;
  im.setAttribute('data-kz-path',ip);im.setAttribute('src',BLANK);im.removeAttribute('loading');
 });
 // SVG <image href> (none on the location pages any more) are decrypted too
 Array.prototype.slice.call(doc.querySelectorAll('svg image[href]')).forEach(function(im){
  var ip=pathOf(im.getAttribute('href'));
  if(!ip)return;
  im.setAttribute('data-kz-path',ip);im.setAttribute('href',BLANK);im.setAttribute('data-kz-eager','1');
 });
 pm('assets');
 // swap into the live document (nodes are moved, not copied)
 document.title=doc.title||'Kaizo Atlas';
 if(doc.documentElement.getAttribute('lang'))document.documentElement.setAttribute('lang',doc.documentElement.getAttribute('lang'));
 Array.prototype.slice.call(document.head.querySelectorAll('title')).forEach(function(t){t.parentNode.removeChild(t)});
 var t0=document.createElement('title');t0.textContent=doc.title||'Kaizo Atlas';document.head.appendChild(t0);
 Array.prototype.slice.call(doc.head.childNodes).forEach(function(n){
  if(n.nodeName==='TITLE'||(n.nodeName==='META'&&(n.getAttribute('charset')||n.getAttribute('name')==='viewport')))return;
  document.head.appendChild(document.adoptNode(n));
 });
 resetBody();
 Array.prototype.slice.call(doc.body.attributes).forEach(function(a){document.body.setAttribute(a.name,a.value)});
 Array.prototype.slice.call(doc.body.childNodes).forEach(function(n){document.body.appendChild(document.adoptNode(n))});
 pm('swap');
 // run the page's scripts in document order (fresh elements so they execute)
 Array.prototype.slice.call(document.querySelectorAll('script')).forEach(function(old){
  var s=document.createElement('script');
  Array.prototype.slice.call(old.attributes).forEach(function(a){s.setAttribute(a.name,a.value)});
  s.text=old.textContent;
  old.parentNode.replaceChild(s,old);
 });
 pm('scripts-run');
 var live=Array.prototype.slice.call(document.querySelectorAll('[data-kz-path]'));
 var urlCache={};
 // pictures go through the shared queue (10 at a time); eager ones first, then the lazy ones nearest the top of the screen
 var urlFor=function(p,prio){
  if(urlCache[p])return urlCache[p];
  var job=kzBlob(ROOT+p,prio); // p is already a site-root path (pathOf); kzBlob resolves again against the page, so give it the absolute address (1 Dec: item icons on loc/ pages asked for loc/img/...)
  urlCache[p]=job.promise.then(function(b){return URL.createObjectURL(b)});
  urlCache[p].job=job;
  return urlCache[p];
 };
 var isSvgImg=function(im){return im.tagName.toLowerCase()==='image'};
 var mapFailed=function(im){
  if(im.id!=='map-pic')return;
  var e=document.getElementById('map-err');if(e)e.className='map-err show';
 };
 var load=async function(im,prio){
  if(im.getAttribute('data-kz-done'))return;im.setAttribute('data-kz-done','1');
  var p=im.getAttribute('data-kz-path');
  try{
   var u=await urlFor(p,prio);
   if(isSvgImg(im)){im.setAttribute('href',u);im.setAttributeNS('http://www.w3.org/1999/xlink','xlink:href',u)}
   else{im.onerror=function(){mapFailed(im)};im.src=u}
  }catch(e){
   if(e&&e.message==='cancelled'){delete urlCache[p];im.removeAttribute('data-kz-done');return}
   if(!isSvgImg(im))im.alt=(im.alt||'')+' (could not be loaded)';
   mapFailed(im);
  }
 };
 var lazy=[];
 live.forEach(function(im){if(im.getAttribute('data-kz-eager'))load(im,0);else lazy.push(im)});
 if('IntersectionObserver' in window){
  var io=new IntersectionObserver(function(es){es.forEach(function(e){
   var im=e.target,p=im.getAttribute('data-kz-path');
   if(e.isIntersecting){
    load(im,1+Math.max(0,Math.round(e.boundingClientRect.top/200)));
    io.unobserve(im);
   }
  })},{rootMargin:'400px'});
  lazy.forEach(function(im){io.observe(im)});
 }else lazy.forEach(function(im){load(im,1)});
 var lock=el('button',{type:'button','class':'kz-enc-lock'},'Lock');
 lock.addEventListener('click',function(){forget();location.reload()});
 document.body.appendChild(lock);
 pm('ready');
 if(location.hash){try{var tg=document.getElementById(decodeURIComponent(location.hash.slice(1)));if(tg)tg.scrollIntoView()}catch(e){}}
}

// links to encrypted non-page files (e.g. images) open as decrypted blobs
document.addEventListener('click',function(ev){
 if(ev.defaultPrevented||ev.button!==0||ev.ctrlKey||ev.metaKey||ev.shiftKey)return;
 var a=ev.target&&ev.target.closest?ev.target.closest('a[href]'):null;
 if(!a||!key)return;
 var p=pathOf(a.getAttribute('href'));
 if(!p||!TYPES[ext(p)]||ZEXT[ext(p)])return;
 ev.preventDefault();
 var w=window.open('about:blank','_blank');
 fetchPlain(p).then(function(b){var u=blobUrl(b,p);if(w)w.location.href=u;else location.href=u}).catch(function(){if(w)w.close()});
});

async function main(){
 if(!(window.crypto&&crypto.subtle)){
  resetBody();
  document.body.appendChild(el('main',{'class':'kz-enc-box'})).appendChild(el('p',null,'This page needs a secure connection (https) to unlock.'));
  return;
 }
 showStatus('Loading...');
 var metaP;
 try{metaP=fetch(ROOT+'enc-meta.json?t='+Date.now(),{cache:'no-store'}).then(function(r){return r.json()})}catch(e){showUpdate();return}
 startEarly();
 try{meta=await metaP}catch(e){showUpdate();return}
 if(MYV&&meta.b&&MYV!==meta.b){
  // this loader belongs to another build than the pages on the server: reload once, bypassing the cache, then ask
  var tried=sget('sessionStorage','kzReloadedFor');
  if(tried!==meta.b){sset('sessionStorage','kzReloadedFor',meta.b);showStatus('Updating...');hardReload();return}
  showUpdate();return;
 }
 pm('meta');
 key=await storedKey();
 pm('key');
 var note='';
 for(;;){
  var asked=false;
  if(!key){key=await askPassword(note);asked=true}
  showStatus('Unlocking...');
  if(asked)await tick();
  try{await showPage();return}
  catch(e){
   if(e&&e.name==='OperationError'){forget();key=null;note='Please enter the password again.'}
   else{showUpdate();return}
  }
 }
}
main();
})();
