import {readFileSync,writeFileSync,readdirSync,mkdirSync} from 'node:fs'
const I=process.env.MAKEFUN_INPUT_DIR??'/input', O=process.env.MAKEFUN_OUTPUT_DIR??'/output'
const V='#VALUE!', D='#DIV/0!', U='#NUM!', R='#REF!', A='#N/A', NAME='#NAME?'
const fail=e=>{throw e}
const fin=x=>Number.isFinite(x)?x:fail(U)
const num=x=>{
 if(typeof x!='string')return +x
 let m=/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?)\s*(%?)\s*$/i.exec(x)
 return m?+m[1]/(m[2]?100:1):fail(V)
}
const str=x=>typeof x=='number'?String(+x.toPrecision(15)):typeof x=='boolean'?String(x).toUpperCase():x??''
const bool=x=>typeof x!='string'?!!x:/^(true|false)$/i.test(x)?x.toUpperCase()=='TRUE':fail(V)
const empty=x=>typeof x=='string'?'':typeof x=='boolean'?false:0
function cmp(x,y){
 x??=empty(y); y??=empty(x)
 if(typeof x!=typeof y)return 'nsb'.indexOf((typeof x)[0])-'nsb'.indexOf((typeof y)[0])
 if(typeof x=='string'){x=x.toLowerCase();y=y.toLowerCase()}
 return +(x>y)-+(x<y)
}
function binary(op,l,r){
 let x=l()
 if(op=='&')return str(x)+str(r())
 if(/[<>=]/.test(op)){
  let c=cmp(x,r())
  return {'=':c==0,'<>':c!=0,'<':c<0,'>':c>0,'<=':c<=0,'>=':c>=0}[op]
 }
 x=num(x);let y=num(r())
 if(op=='/'&&!y||op=='^'&&!x&&y<0)fail(D)
 if(op=='^'&&!x&&!y)fail(U)
 return fin(op=='+'?x+y:op=='-'?x-y:op=='*'?x*y:op=='/'?x/y:x**y)
}
const floor=Math.floor
function serial(y,m,d){
 if(y<1900||y>9999)fail(U)
 let t=y*12+(m-1);y=floor(t/12);m=t-y*12
 if(m<2)y--
 let era=floor(y/400), k=y-era*400
 return era*146097+365*k+floor(k/4)-floor(k/100)+floor((153*((m+10)%12)+2)/5)+(d-1)-693899
}
const bounded=x=>x<61||x>2958465?fail(U):x
function call(f,args,get){
 let [a,b,c,d]=args,n=args.length
 const arg=(lo,hi=lo)=>{if(n<lo||n>hi)fail(V)}
 const int=a=>Math.trunc(num(a()))
 if(['SUM','AVERAGE','COUNT','MIN','MAX','CONCAT'].includes(f)){
  let count=0,sum=0,min=Infinity,max=-Infinity,s=''
  for(let a of args)for(let id of a.ids??[0]){
   try{
    let x=id?get(id):a()
    if(f=='CONCAT'){s+=str(x);continue}
    if(id&&typeof x!='number'||f=='COUNT'&&x===null)continue
    x=num(x);count++;sum+=x;min=Math.min(min,x);max=Math.max(max,x)
   }catch(e){if(f!='COUNT')throw e}
  }
  if(f=='CONCAT')return s
  if(f=='COUNT')return count
  if(f=='AVERAGE')return count?fin(sum/count):fail(D)
  return f=='SUM'?fin(sum):count?(f=='MIN'?min:max):0
 }
 if(f=='IF'){arg(2,3);return bool(a())?b():c?c():false}
 if(f=='LEN'||f=='LEFT'||f=='RIGHT'){
  arg(1,f=='LEN'?1:2)
  let s=str(a()),k=b?int(b):1
  if(k<0)fail(V)
  return f=='LEN'?s.length:f=='LEFT'?s.slice(0,k):k?s.slice(-k):''
 }
 if(f=='DATE'){arg(3);return bounded(serial(int(a),int(b),int(c)))}
 if(['YEAR','MONTH','DAY'].includes(f)){
  arg(1);let z=bounded(floor(num(a())))+693899,e=floor(z/146097),day=z-e*146097
  let k=floor((day-floor(day/1460)+floor(day/36524)-floor(day/146096))/365)
  day-=365*k+floor(k/4)-floor(k/100)
  let m=floor((5*day+2)/153)
  return f=='DAY'?day-floor((153*m+2)/5)+1:f=='MONTH'?(m+2)%12+1:e*400+k+(m>=10)
 }
 let index=f=='INDEX',vl=f=='VLOOKUP'
 if(!index&&!vl&&f!='MATCH')fail(NAME)
 arg(vl?3:2,vl?4:3)
 let key=index?0:a()
 if(key===null)fail(A)
 let q=index?a:b,ids=q.ids,w=q.w
 if(!ids)fail(V)
 let h=ids.length/w,row=1,col=1
 if(index){
  row=int(b)
  if(c)col=int(c)
  else if(h==1&&w>1){col=row;row=1}
 }else{
  if(vl)col=int(c)
  let mode=vl?(d?+bool(d()):1):c?Math.sign(int(c)):1
  if(col<1)fail(V)
  if(col>w)fail(R)
  if(!vl&&h>1&&w>1)fail(A)
  let hit=-1,step=vl?w:1
  for(let i=0;i<ids.length;i+=step){
   let x
   try{x=get(ids[i])}catch{continue}
   if(typeof x!=typeof key)continue
   let rel=cmp(x,key)
   if(!mode){if(rel==0){hit=i;break}}
   else if(mode*rel<=0)hit=i
   else break
  }
  if(hit<0)fail(A)
  if(!vl)return hit+1
  row=hit/w+1
 }
 if(row<1||col<1)fail(V)
 if(row>h||col>w)fail(R)
 return get(ids[(row-1)*w+col-1])
}
const addr=s=>+s.slice(1)*32+s.charCodeAt(0)-64
function parse(src,deps,get){
 const ts=src.match(/"(?:[^"]|"")*"|\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?(?![\w.(])|[A-Za-z_][\w.]*|\d+(?:\.\d+)?|<>|<=|>=|\S/g)
 let i=0
 function expr(level=0){
  let t=ts[i++],a
  if(t=='('){a=expr();i++}
  else if(t=='-'||t=='+'){let b=expr(7);a=()=>t=='+'?b():-num(b())}
  else if(t[0]=='"')a=()=>t.slice(1,-1).replaceAll('""','"')
  else if(/^\d/.test(t))a=()=>+t
  else if(ts[i]=='('){
   i++;let args=[]
   while(ts[i]!=')'){args.push(expr());if(ts[i]==',')i++}
   i++;a=()=>call(t.toUpperCase(),args,get)
  }else if(/^\$?[A-Z]\$?[1-9]\d{0,2}(:|$)/.test(t)){
   let [p,q=p]=t.replaceAll('$','').split(':').map(addr),ids=[]
   for(let r=Math.min(p>>5,q>>5);r<=Math.max(p>>5,q>>5);r++)
    for(let c=Math.min(p%32,q%32);c<=Math.max(p%32,q%32);c++){ids.push(r*32+c);deps.add(r*32+c)}
   a=()=>t.includes(':')?fail(V):get(p)
   a.ids=ids;a.w=Math.abs(p%32-q%32)+1
  }else a=()=>boolName(t.toUpperCase())
  while(i<ts.length){
   let op=ts[i],k=['',' = <> < > <= >= ',' & ',' + - ',' * / ',' ^ ',' % '].findIndex(s=>s.includes(' '+op+' '))
   if(k<level)break
   i++;let left=a
   if(k==6)a=()=>num(left())/100
   else{let right=expr(k+1);a=()=>binary(op,left,right)}
  }
  return a
 }
 return expr()
}
const boolName=t=>t=='TRUE'?true:t=='FALSE'?false:fail(NAME)
function workbook(text){
 let values=[],forms=[],order=[],stack=[],seq=0
 const get=id=>{let x=values[id];return typeof x=='symbol'?fail(x.description):x??null}
 for(let line of text.split('\n')){
  if(!line)continue
  let [ref,s]=line.split('\t'),id=addr(ref)
  if(s?.[0]=='='){
   let deps=new Set()
   forms[id]={run:parse(s.slice(1),deps,get),deps,id};order.push([ref,id])
  }else values[id]=s?.[0]=="'"?s.slice(1):s=='TRUE'||s=='FALSE'?boolName(s):/^-?\d+(\.\d+)?$/.test(s)?+s:s
 }
 // Tarjan emits dependencies before readers, so each acyclic cell runs once.
 function visit(root){
  let path=[]
  function push(f){
   f.low=f.seq=++seq;f.edges=f.deps.values();f.open=true
   stack.push(f);path.push(f)
  }
  push(root)
  while(path.length){
   let f=path.at(-1),edge=f.edges.next()
   if(!edge.done){
    let g=forms[edge.value]
    if(g&&!g.seq)push(g)
    else if(g?.open)f.low=Math.min(f.low,g.seq)
    continue
   }
   path.pop()
   let parent=path.at(-1)
   if(parent)parent.low=Math.min(parent.low,f.low)
   if(f.low!=f.seq)continue
   let cycle=stack.at(-1)!=f||f.deps.has(f.id),g
   do{
    g=stack.pop();g.open=false
    try{values[g.id]=cycle?Symbol('#CIRC!'):g.run()??0}catch(e){values[g.id]=Symbol(e)}
   }while(g!=f)
  }
 }
 return order.map(([ref,id])=>{
  if(!forms[id].seq)visit(forms[id])
  let x=values[id]
  return ref+'\t'+(typeof x=='symbol'?x.description:typeof x=='string'?JSON.stringify(x):typeof x=='boolean'?str(x):String(x))+'\n'
 }).join('')
}
for(let id of readdirSync(I).sort()){
 mkdirSync(O+'/'+id,{recursive:true})
 writeFileSync(O+'/'+id+'/values.txt',workbook(readFileSync(I+'/'+id+'/workbook.txt','utf8')))
}
