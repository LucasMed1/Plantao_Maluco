// Plantão Hospitalar: protótipo de logística com A* e FSM em JavaScript puro.
const GRID_W=23,GRID_H=15,CELL=36,TICK_MS=450,TOTAL_MS=6*60*1000,WAVE_MS=90*1000;
const MEDICINE_DEADLINE=30_000;
const SPAWN_INTERVALS=[22_000,16_000,11_000,7_500];
const WAVE_PACE=['1 por vez · 22 s','2 por vez · 16 s','3 por vez · 11 s','4 por vez · 7,5 s'];
const DIRS=[[-1,0],[1,0],[0,-1],[0,1]],$=id=>document.getElementById(id);
const canvas=$('game'),ctx=canvas.getContext('2d');canvas.width=GRID_W*CELL*2;canvas.height=GRID_H*CELL*2;ctx.scale(2,2);

const grid=Array.from({length:GRID_H},(_,r)=>Array.from({length:GRID_W},(_,c)=>(r===0||r===GRID_H-1||c===0||c===GRID_W-1)?'#':'.'));
for(let r=1;r<=6;r++)grid[r][7]='#';grid[3][7]='.';
for(let r=1;r<=6;r++)grid[r][15]='#';grid[4][15]='.';
for(let r=8;r<=13;r++)grid[r][7]='#';grid[10][7]='.';
for(let r=8;r<=13;r++)grid[r][15]='#';grid[11][15]='.';

const ENTRY=[7,11],PHARMACY=[2,10],PLAYER_START=[7,12];
const BED_POSITIONS=[[2,2],[3,5],[5,2],[9,2],[12,5],[2,18],[3,20],[5,18],[9,20],[12,18]];
const BEDS=BED_POSITIONS.map((pos,i)=>({id:i+1,pos,reservedBy:null,status:'Livre'}));
const QUEUE_SPOTS=[[7,11],[6,11],[8,11],[7,10],[7,12],[6,10],[8,12],[6,12],[8,10]];
const SEVERITIES=[
 {name:'Verde',color:'#20a879',weight:3,doses:1,points:10},
 {name:'Amarelo',color:'#e7aa2e',weight:2,doses:2,points:20},
 {name:'Vermelho',color:'#e8505b',weight:1,doses:3,points:30}
];
const STATE_LABEL={fila:'Na fila',indoParaLeito:'Indo ao leito',aguardandoCura:'Aguardando remédio',critico:'Crítico — menos de 10 s'};
const NURSE_LABEL={ocioso:'Ocioso',reavaliando:'Escolhendo paciente',indoFarmacia:'Indo à farmácia',buscandoRemedio:'Pegando remédio',indoPaciente:'Indo ao leito',entregando:'Entregando dose'};
let S,lastMoveAt=0;

function isWall(pos){return pos[0]<0||pos[0]>=GRID_H||pos[1]<0||pos[1]>=GRID_W||grid[pos[0]][pos[1]]==='#'}
function same(a,b){return a[0]===b[0]&&a[1]===b[1]}
function distance(a,b){return Math.abs(a[0]-b[0])+Math.abs(a[1]-b[1])}
function patientAt(pos,exceptId=null){return S.patients.some(p=>p.id!==exceptId&&same(p.pos,pos))}

// A*: Manhattan como heurística; evita congestionamentos quando há outro caminho disponível.
function findPath(start,target,actor=null){
 const key=p=>p[0]*GRID_W+p[1],heuristic=p=>Math.abs(p[0]-target[0])+Math.abs(p[1]-target[1]);
 const open=[{pos:[...start],g:0,f:heuristic(start),prev:null}],best=new Map([[key(start),0]]),closed=new Set();
 while(open.length){
  open.sort((a,b)=>a.f-b.f);const n=open.shift(),k=key(n.pos);if(closed.has(k))continue;closed.add(k);
  if(same(n.pos,target)){const path=[];for(let q=n;q;q=q.prev)path.unshift(q.pos);return path}
  for(const [dr,dc] of DIRS){
   const pos=[n.pos[0]+dr,n.pos[1]+dc],pk=key(pos);if(isWall(pos)||closed.has(pk))continue;
   const crowd=patientAt(pos,actor?.id)?3:0,g=n.g+1+crowd;
   if(g>=(best.get(pk)??Infinity))continue;
   best.set(pk,g);open.push({pos,g,f:g+heuristic(pos),prev:n});
  }
 }
 return [];
}

function init(){
 for(const bed of BEDS){bed.reservedBy=null;bed.status='Livre'}
 S={player:[...PLAYER_START],nurse:{pos:[7,10],state:'ocioso',targetId:null,hasMedicine:false,path:[]},medicine:false,patients:[],nextId:1,tick:0,elapsed:0,nextSpawn:5_000,score:0,saved:0,lost:0,paused:false,over:false,debug:false,lastWave:1,message:'Os pacientes estão chegando.'};
 $('overlay').classList.add('hidden');$('pauseBtn')?.classList.remove('active');updateUI();draw();
}

function currentWave(){return Math.min(4,Math.floor(S.elapsed/WAVE_MS)+1)}
function spawnPatient(){
 const roll=Math.random()*100;
 const severity=roll<40?SEVERITIES[0]:roll<80?SEVERITIES[1]:SEVERITIES[2];
 const id=S.nextId++,p={id,name:`Paciente ${String(id).padStart(2,'0')}`,pos:[...ENTRY],state:'fila',severity,medicineTimer:null,medsGiven:0,medsNeeded:severity.doses,points:severity.points,created:S.tick,bedId:null,path:[]};
 const waiting=S.patients.filter(other=>other.state==='fila').length;p.pos=[...(QUEUE_SPOTS[waiting]||QUEUE_SPOTS[QUEUE_SPOTS.length-1])];
 S.patients.push(p);S.message=`${p.name} chegou: prioridade ${severity.name.toLowerCase()}, precisa de ${p.medsNeeded} ${p.medsNeeded===1?'remédio':'remédios'}.`;
}

function allocateBeds(){
 const waiting=S.patients.filter(p=>p.state==='fila').sort((a,b)=>a.severity.weight-b.severity.weight||a.created-b.created);
 for(const p of waiting){
  const free=BEDS.filter(b=>b.reservedBy===null);
  if(!free.length)break;
  const bed=free[Math.floor(Math.random()*free.length)];bed.reservedBy=p.id;bed.status='Reservado';p.bedId=bed.id;p.state='indoParaLeito';p.path=[];
  S.message=`${p.name} recebeu o leito ${bed.id}.`;
 }
}

function releaseBed(p){const bed=BEDS.find(b=>b.id===p.bedId);if(bed){bed.reservedBy=null;bed.status='Livre'}}
function losePatient(p){S.lost++;S.score-=p.points;S.message=`${p.name} morreu: −${p.points} pontos.`;releaseBed(p);S.patients=S.patients.filter(other=>other.id!==p.id)}

function deliverDose(patient,who){
 patient.medsGiven++;
 if(patient.medsGiven>=patient.medsNeeded){
  S.saved++;S.score+=patient.points;releaseBed(patient);S.patients=S.patients.filter(other=>other.id!==patient.id);
  S.message=`${who} estabilizou ${patient.name}: +${patient.points} pontos.`;
 }else{
  patient.medicineTimer=MEDICINE_DEADLINE;patient.state='aguardandoCura';
  S.message=`${who} entregou a dose ${patient.medsGiven}/${patient.medsNeeded}. O prazo reiniciou em 30 s.`;
 }
}

function movePatient(p){
 if(p.state!=='indoParaLeito')return;
 const bed=BEDS.find(b=>b.id===p.bedId);if(!bed)return;
 p.path=findPath(p.pos,bed.pos,p);
 if(p.path.length>1)p.pos=[...p.path[1]];
 if(same(p.pos,bed.pos)){p.state='aguardandoCura';p.medicineTimer=MEDICINE_DEADLINE;bed.status='Ocupado';p.path=[];S.message=`${p.name} chegou ao leito: você tem 30 s para a primeira dose.`}
}

function nurseTarget(){return S.patients.find(p=>p.id===S.nurse.targetId)}
function needsDose(p){return p&&['aguardandoCura','critico'].includes(p.state)&&p.medsGiven<p.medsNeeded}
function chooseNurseTarget(){
 return S.patients.filter(needsDose).sort((a,b)=>(a.medicineTimer??MEDICINE_DEADLINE)-(b.medicineTimer??MEDICINE_DEADLINE)||a.severity.weight-b.severity.weight||a.created-b.created)[0]||null;
}
function pathToPatient(n,p){
 const goals=DIRS.map(([dr,dc])=>[p.pos[0]+dr,p.pos[1]+dc]).filter(pos=>!isWall(pos));
 return goals.map(goal=>findPath(n.pos,goal)).filter(path=>path.length).sort((a,b)=>a.length-b.length)[0]||[];
}
function moveNurse(){
 const n=S.nurse;let target=nurseTarget();
 if(n.targetId!==null&&!needsDose(target)){n.targetId=null;n.state='reavaliando';target=null;n.path=[]}

 if(n.state==='entregando'){
  if(needsDose(target)&&n.hasMedicine){n.hasMedicine=false;deliverDose(target,'Enfermeiro auxiliar')}
  n.targetId=null;n.state='reavaliando';n.path=[];return;
 }
 if(n.state==='ocioso'||n.state==='reavaliando'){
  target=chooseNurseTarget();
  if(!target){n.targetId=null;n.state='ocioso';n.path=[];return}
  n.targetId=target.id;n.state=n.hasMedicine?'indoPaciente':'indoFarmacia';
 }
 if(n.state==='buscandoRemedio'){
  n.hasMedicine=true;n.state='indoPaciente';n.path=[];return;
 }
 if(n.state==='indoFarmacia'){
  if(same(n.pos,PHARMACY)){n.state='buscandoRemedio';n.path=[];return}
  n.path=findPath(n.pos,PHARMACY);
  if(n.path.length>1)n.pos=[...n.path[1]];
  if(same(n.pos,PHARMACY)){n.state='buscandoRemedio';n.path=[]}
  return;
 }
 if(n.state==='indoPaciente'){
  target=nurseTarget();if(!needsDose(target)){n.targetId=null;n.state='reavaliando';n.path=[];return}
  if(distance(n.pos,target.pos)<=1){n.state=n.hasMedicine?'entregando':'indoFarmacia';n.path=[];return}
  if(!n.hasMedicine){n.state='indoFarmacia';return}
  n.path=pathToPatient(n,target);
  if(n.path.length>1)n.pos=[...n.path[1]];
  if(distance(n.pos,target.pos)<=1){n.state='entregando';n.path=[]}
 }
}

function tick(){
 if(S.paused||S.over)return;
 S.tick++;S.elapsed=Math.min(TOTAL_MS,S.elapsed+TICK_MS);
 if(S.elapsed>=TOTAL_MS){finishShift();updateUI();draw();return}
 const wave=currentWave();
 if(wave!==S.lastWave){S.lastWave=wave;S.message=`Onda ${wave}: ${WAVE_PACE[wave-1].toLowerCase()}.`}
 if(S.elapsed>=S.nextSpawn){
  for(let i=0;i<wave;i++)spawnPatient();
  S.message=`Onda ${wave}: chegaram ${wave} ${wave===1?'paciente':'pacientes'} de uma vez.`;
  S.nextSpawn=S.elapsed+SPAWN_INTERVALS[wave-1];
 }
 allocateBeds();
 for(const p of [...S.patients]){
  if(['aguardandoCura','critico'].includes(p.state)){
   p.medicineTimer=Math.max(0,p.medicineTimer-TICK_MS);
   if(p.medicineTimer<=0){losePatient(p);continue}
   p.state=p.medicineTimer<=10_000?'critico':'aguardandoCura';
  }else movePatient(p);
 }
 moveNurse();
 allocateBeds();updateUI();draw();
}

function movePlayer(dr,dc){
 if(S.paused||S.over)return;
 const now=performance.now();if(now-lastMoveAt<125)return;lastMoveAt=now;
 const pos=[S.player[0]+dr,S.player[1]+dc];if(!isWall(pos))S.player=pos;
 draw();
}

function interact(){
 if(S.paused||S.over)return;
 if(!S.medicine){
  if(distance(S.player,PHARMACY)<=1){S.medicine=true;S.message='Você pegou um remédio. Leve-o a um paciente.'}
  else S.message='Vá até a farmácia 💊 e aperte Espaço para pegar um remédio.';
 }else{
  const patient=S.patients.find(p=>['aguardandoCura','critico'].includes(p.state)&&distance(S.player,p.pos)<=1);
  if(patient){
   S.medicine=false;deliverDose(patient,'Você');
  }
  else S.message='Fique ao lado de um paciente e aperte Espaço para entregar o remédio.';
 }
 updateUI();draw();
}

function finishShift(){
 S.over=true;S.message='O plantão de 6 minutos terminou.';
 $('overlay').innerHTML=`<div class="overlay-box"><h2>Plantão encerrado</h2><p>Pontuação final: ${S.score}<br>Pacientes salvos: ${S.saved}<br>Pacientes perdidos: ${S.lost}</p><button id="playAgain">Jogar novamente</button></div>`;
 $('overlay').classList.remove('hidden');$('playAgain').addEventListener('click',init);
}

function togglePause(){if(S.over)return;S.paused=!S.paused;$('pauseBtn')?.classList.toggle('active',S.paused);S.message=S.paused?'Plantão pausado.':'Plantão retomado.';updateUI();draw()}

function updateUI(){
 const remaining=Math.max(0,TOTAL_MS-S.elapsed),mins=Math.floor(remaining/60000),secs=Math.floor((remaining%60000)/1000);
 $('clock').textContent=`${String(mins).padStart(2,'0')}:${String(secs).padStart(2,'0')}`;
 const wave=currentWave();$('wave').textContent=`Onda ${wave} de 4`;$('wavePace').textContent=WAVE_PACE[wave-1];
 $('score').textContent=S.score;$('saved').textContent=S.saved;$('lost').textContent=S.lost;
 $('message').textContent=S.paused?'Plantão pausado.':S.message;
 $('inventory').textContent=`Remédio: ${S.medicine?'na mão':'nenhum'}`;
 const assigned=nurseTarget();$('nurseStatus').textContent=`Auxiliar: ${NURSE_LABEL[S.nurse.state]}${assigned?` · ${assigned.name}`:''}${S.nurse.hasMedicine?' · com remédio':''}`;
}

function draw(){
 ctx.clearRect(0,0,GRID_W*CELL,GRID_H*CELL);
 for(let r=0;r<GRID_H;r++)for(let c=0;c<GRID_W;c++){
  const x=c*CELL,y=r*CELL;
  if(grid[r][c]==='#'){ctx.fillStyle='#243647';ctx.fillRect(x,y,CELL,CELL);ctx.fillStyle='#2d4153';ctx.fillRect(x+2,y+2,CELL-4,CELL-4)}
  else{ctx.fillStyle=(r+c)%2?'#d8e2e2':'#cfdddc';ctx.fillRect(x,y,CELL,CELL);ctx.strokeStyle='#c0cece';ctx.lineWidth=.6;ctx.strokeRect(x+.5,y+.5,CELL-1,CELL-1)}
 }
 drawIcon(ENTRY,'🚑','#b2d9e8');ctx.fillStyle='#263b4a';ctx.font='bold 8px sans-serif';ctx.textAlign='center';ctx.fillText('ENTRADA',ENTRY[1]*CELL+CELL/2,ENTRY[0]*CELL+CELL-3);
 drawIcon(PHARMACY,'💊','#c1d8ed');ctx.fillStyle='#263b4a';ctx.font='bold 8px sans-serif';ctx.textAlign='center';ctx.fillText('FARMÁCIA',PHARMACY[1]*CELL+CELL/2,PHARMACY[0]*CELL+CELL-3);
 for(const bed of BEDS){const color=bed.status==='Livre'?'#b5d8ce':bed.status==='Reservado'?'#efd18b':'#e9aaa3';drawIcon(bed.pos,'🛏️',color)}
 if(S.debug)drawDebug();
 for(const p of S.patients)drawPatient(p);
 drawIcon(S.nurse.pos,S.nurse.hasMedicine?'🧑‍⚕️💊':'🧑‍⚕️','#d7c9f1',S.nurse.hasMedicine?18:22);
 if(S.debug){ctx.font='bold 7px sans-serif';ctx.textAlign='center';ctx.lineWidth=2;ctx.strokeStyle='#fff';ctx.strokeText(NURSE_LABEL[S.nurse.state],S.nurse.pos[1]*CELL+CELL/2,S.nurse.pos[0]*CELL-2);ctx.fillStyle='#362c4d';ctx.fillText(NURSE_LABEL[S.nurse.state],S.nurse.pos[1]*CELL+CELL/2,S.nurse.pos[0]*CELL-2)}
 drawIcon(S.player,S.medicine?'🧍💊':'🧍','#a9d3ee',S.medicine?18:23);
}

function drawIcon(pos,icon,bg,size=23){const x=pos[1]*CELL,y=pos[0]*CELL;ctx.fillStyle=bg;ctx.fillRect(x+2,y+2,CELL-4,CELL-4);ctx.font=`${size}px "Segoe UI Emoji",sans-serif`;ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText(icon,x+CELL/2,y+CELL/2-1)}
function drawPatient(p){
 const x=p.pos[1]*CELL,y=p.pos[0]*CELL;ctx.fillStyle=p.severity.color;ctx.beginPath();ctx.arc(x+CELL/2,y+CELL/2+8,5,0,Math.PI*2);ctx.fill();
 ctx.font='22px "Segoe UI Emoji",sans-serif';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText('🧑',x+CELL/2,y+CELL/2-4);
 const waiting=['aguardandoCura','critico'].includes(p.state),progress=waiting?p.medicineTimer/MEDICINE_DEADLINE*100:0;
 ctx.fillStyle='#374b56';ctx.fillRect(x+6,y+3,CELL-12,3);if(waiting){ctx.fillStyle=p.severity.color;ctx.fillRect(x+6,y+3,(CELL-12)*Math.max(0,progress)/100,3);ctx.fillStyle='#253744';ctx.font='bold 7px sans-serif';ctx.textAlign='right';ctx.fillText(`${Math.ceil(p.medicineTimer/1000)}s`,x+CELL-4,y+11)}
 ctx.fillStyle='#253744';ctx.font='bold 8px sans-serif';ctx.textAlign='center';ctx.fillText(`💊 ${p.medsGiven}/${p.medsNeeded}`,x+CELL/2,y+CELL-4);
 ctx.fillStyle='#253744';ctx.font='bold 6px sans-serif';ctx.textAlign='left';ctx.fillText(`${p.points}pt`,x+3,y+11);
 if(S.debug){const label={fila:'FILA',indoParaLeito:'LEITO',aguardandoCura:'AGUARDA',critico:'CRÍTICO'}[p.state];ctx.font='bold 7px sans-serif';ctx.textAlign='center';ctx.lineWidth=2;ctx.strokeStyle='#fff';ctx.strokeText(label,x+CELL/2,y-2);ctx.fillStyle='#14232d';ctx.fillText(label,x+CELL/2,y-2)}
}

function drawDebug(){
 for(const p of S.patients){if(p.path.length<2)continue;ctx.beginPath();ctx.strokeStyle=p.severity.color;ctx.lineWidth=2;ctx.setLineDash([4,3]);p.path.forEach((pos,i)=>{const x=pos[1]*CELL+CELL/2,y=pos[0]*CELL+CELL/2;if(i===0)ctx.moveTo(x,y);else ctx.lineTo(x,y)});ctx.stroke();ctx.setLineDash([])}
 if(S.nurse.path.length>1){ctx.beginPath();ctx.strokeStyle='#7546b8';ctx.lineWidth=3;ctx.setLineDash([5,3]);S.nurse.path.forEach((pos,i)=>{const x=pos[1]*CELL+CELL/2,y=pos[0]*CELL+CELL/2;if(i===0)ctx.moveTo(x,y);else ctx.lineTo(x,y)});ctx.stroke();ctx.setLineDash([])}
 ctx.fillStyle='#10202b';ctx.font='bold 11px sans-serif';ctx.textAlign='left';ctx.fillText('F1 · Rotas A* / estados FSM',8,14);
}

const keys={arrowup:[-1,0],w:[-1,0],arrowdown:[1,0],s:[1,0],arrowleft:[0,-1],a:[0,-1],arrowright:[0,1],d:[0,1]};
window.addEventListener('keydown',e=>{
 if(e.ctrlKey||e.metaKey||e.altKey)return;
 const k=e.key.toLowerCase();
 if(keys[k]){e.preventDefault();movePlayer(...keys[k])}
 else if(k===' '){e.preventDefault();interact()}
 else if(k==='p'){e.preventDefault();togglePause()}
 else if(k==='r'){e.preventDefault();init()}
 else if(k==='f1'){e.preventDefault();S.debug=!S.debug;draw()}
});
$('restartBtn').addEventListener('click',init);
init();setInterval(tick,TICK_MS);
