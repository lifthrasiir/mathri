# genir.py : the programs of gammainc (binary64) from a small language: for each part a value function `xF`, a MathriIR term `xIR` and `xIR_eval`
import ast,sys
F64,U64,U32,B='f64','u64','u32','bool'
LT={'f64':'Binary64','u64':'BitVec 64','u32':'BitVec 32','bool':'Bool'}
SIMP='Exp.evalP, Env.get, mulEIR_eval, maIR_evalP'
LEM=[('mulEIR ','mulEIR_eval'),('maIR ','maIR_evalP'),('slIR ','slIR_evalF, List.map_cons, Src.val'),('.t2sV ','t2sV_evalP'),('residV ','residV_eval'),('pMulV ','pMulV_eval'),('gpairIR ','gpairIR_eval'),
 ('fSrc ','fSrc_val'),('cSrc ','cSrc_val'),('tSrc ','tSrc_val'),('eSrc ','eSrc_val'),('mulPairIR ','mulPairIR_eval'),('vT0IR ','vT0IR_eval'),('serIR ','serIR_eval'),('fracIR ','fracIR_eval'),('temIR ','temIR_eval'),('qhIR ','qhIR_eval')]
def mktac(t):
    L=[l for k,l in LEM if k in t.ir]
    if not L: return 'by rfl'
    if 'slIR ' in t.ir and '[' in t.ir and 'Src ' not in t.ir: L.append('List.map_nil')
    if any(k in t.ir for k in('(.var','.ite','.add64','.sub64','.mul64','.f64','mulEIR','maIR')): L.insert(0,'Exp.evalP')
    if '.succ' in t.ir or '.zero' in t.ir: L.append('Env.get')
    return f'by simp only [{", ".join(L)}]'
G={}   # gadgets: name -> (IR name, value name, eval theorem, kinds of args, result types or type, extra)
class T:  # typed term: IR text, value text, type, var index or None
    def __init__(s,ir,val,ty,var=None): s.ir,s.val,s.ty,s.var=ir,val,ty,var
def vt(k): return '.zero' if k==0 else '('+'.succ ('*k+'.zero'+')'*k+')'
class Part:
    def __init__(s,name,params,doc,pre='',types=None): # params: [(name,ty)] ; statement params (Lean binders) in pre
        s.name,s.params,s.doc,s.pre=name,params,doc,pre
    def run(s,src):
        s.ctx=[]; s.ty=dict(s.params); s.lines=[]; s.vlines=[]; s.prf=[]; s.note=None
        for ln in src.strip().split('\n'):
            ln=ln.strip()
            if not ln: continue
            if ln[0]=='#': s.lines.append(f'  .note (.rem "{ln[1:].strip()}") <|'); continue
            if ln.startswith('ret '):
                t=s.ex(ast.parse(ln[4:],mode='eval').body); s.res=t; break
            l,r=ln.split('=',1); r=ast.parse(r.strip(),mode='eval').body; l=l.strip()
            if l[0]=='(':
                ns=[x.strip() for x in l[1:-1].split(',')]; t=s.ex(r); assert isinstance(t.ty,tuple) and len(t.ty)==len(ns),(ln,t.ty)
                nm=', '.join(f'"{x}"' for x in ns)
                wn={2:'unp2',3:'unpK',4:'unp4'}[len(ns)]; s.lines.append(f'  {wn} [{nm}] ({t.ir}) <|')
                acc=['.1','.2.1','.2.2.1','.2.2.2.1'][:len(ns)]
                for x,a,ty in zip(ns,acc,t.ty): s.vlines.append(f'  bnd ({t.val}){a} fun {x} =>'); s.ctx.insert(0,x); s.ty[x]=ty
                s.prf.append(({2:'unpF',3:'unpKF',4:'unpF4'}[len(ns)],t,ns))
            else:
                t=s.ex(r); s.lines.append(f'  .let_ "{l}" ({t.ir}) <|'); s.vlines.append(f'  bnd {t.val} fun {l} =>'); s.ctx.insert(0,l); s.ty[l]=t.ty
                s.prf.append(('letF',t,[l]))
        return s
    def name_(s,n):
        if n in s.ctx:
            k=s.ctx.index(n); return T(f'(.var {vt(k)})',n,s.ty[n],vt(k))
        assert n in s.ty,n
        k=len(s.ctx); v=f'v_{n}' if k==0 else '('+'.succ ('*k+f'v_{n}'+')'*k+')'
        return T(f'(.var {v})',n,s.ty[n],v)
    def ex(s,e):
        if isinstance(e,ast.Name): return T(f'(.bconst {e.id})',e.id,B) if e.id in('true','false') else s.name_(e.id)
        if isinstance(e,ast.Constant): raise Exception('constant')
        if isinstance(e,ast.UnaryOp):
            a=s.ex(e.operand); return T(f'(.neg64 {a.ir})',f'(-{a.val})',F64)
        if isinstance(e,ast.BinOp):
            a,b=s.ex(e.left),s.ex(e.right); assert a.ty==b.ty==F64,(ast.dump(e),a.ty,b.ty)
            o,c={ast.Mult:('mul64','*'),ast.Add:('add64','+'),ast.Sub:('sub64','-'),ast.Div:('div64','/')}[type(e.op)]
            return T(f'(.{o} {a.ir} {b.ir})',f'({a.val} {c} {b.val})',F64)
        if isinstance(e,ast.Tuple):
            xs=[s.ex(x) for x in e.elts]; ir='.tnil'
            for x in reversed(xs): ir=f'(.tcons {x.ir} {ir})'
            return T(ir,'('+', '.join(x.val for x in xs)+', ())',tuple(x.ty for x in xs))
        f=e.func.id; A=e.args; lit=lambda x: ast.literal_eval(x)
        if f=='f64': w=lit(A[0]); return T(f'(.f64 {w})',f'(d64 {w})',F64)
        if f=='u64': w=lit(A[0]); return T(f'(.word {hex(w)}#64)',f'({hex(w)}#64)',U64)
        if f=='u32': w=lit(A[0]); return T(f'(.word {w}#32)',f'({w}#32)',U32)
        if f in ('true','false'): return T(f'(.bconst {f})',f,B)
        if f in ('shl','shr'):
            a=s.ex(A[0]); k=lit(A[1]); return T(f'(.{f} {a.ir} {k})',f"({a.val} {'<<<' if f=='shl' else '>>>'} {k})",a.ty)
        if f=='tab': # tab(T, idx): a double of the table T (a Lean name)
            i=s.ex(A[1]); t=lit(A[0]); return T(f'(.ofBits64 (.table "" {t} {i.ir}))',f'(rd {t} {i.val})',F64)
        if f=='tab32':
            i=s.ex(A[1]); t=lit(A[0]); return T(f'(.table "" {t} {i.ir})',f'({t}.getD ({i.val}.toNat % {t}.length) 0)',U32)
        if f=='sl': # sl("lean os","i","j",src...)
            os,i,j=[lit(x) for x in A[:3]]; ss=[]; vs=[]
            for x in A[3:]:
                if isinstance(x,ast.Name): v=s.name_(x.id); ss.append(f'.va {v.var}'); vs.append(v.val)
            return T(f'slIR {os} {i} {j} [{", ".join(ss)}]',f'(slF {os} {i} {j} [{", ".join(vs)}])',(F64,F64))
        if f=='poly': # poly("os","i","j",s,y,"srcs with ⟪o1⟫ ⟪o2⟫","vals", o1,o2)
            os,i,j=[lit(x) for x in A[:3]]; sv,yv=s.name_(A[3].id),s.name_(A[4].id); src,val=lit(A[5]),lit(A[6]); os_=[s.name_(x.id) for x in A[7:]]
            return T(f'slIR {os} {i} {j} (.va {sv.var} :: .va {yv.var} :: {src} {" ".join(o.var for o in os_)})',f'(slF {os} {i} {j} ({sv.val} :: {yv.val} :: {val} {" ".join(o.val for o in os_)}))',(F64,F64))
        if f=='call': # call("lean call text with {0}..: IR","value text", types, args): args as IR expressions
            xs=[s.ex(x) for x in A[3:]]; ty=lit(A[2]); return T(lit(A[0]).format(*[x.ir for x in xs]),lit(A[1]).format(*[x.val for x in xs]),ty)
        if f in G:
            irn,vn,ty=G[f]; xs=[s.name_(x.id) for x in A]
            return T(f'({irn} {" ".join(x.var for x in xs)})',f'({vn} {" ".join(x.val for x in xs)})',ty)
        xs=[s.ex(x) for x in A]; I=' '.join(x.ir for x in xs); V=[x.val for x in xs]
        if f=='iadd': return T(f'(.iadd {I})',f'({V[0]} + {V[1]})',xs[0].ty)
        if f=='isub': return T(f'(.isub {I})',f'({V[0]} - {V[1]})',xs[0].ty)
        if f=='imul': return T(f'(.imul {I})',f'({V[0]} * {V[1]})',xs[0].ty)
        if f=='band': return T(f'(.and {I})',f'({V[0]} &&& {V[1]})',xs[0].ty)
        if f=='trunc': return T(f'(.trunc {I})',f'({V[0]}.setWidth 32)',U32)
        if f=='bits': return T(f'(.bits64 {I})',f'(BitVec.ofNat 64 (ExecFloat.Binary.toNatBits {V[0]}))',U64)
        if f=='ofbits': return T(f'(.ofBits64 {I})',f'(ExecFloat.Binary.ofNatBits ({V[0]}).toNat : Binary64)',F64)
        if f=='cvt': return T(f'(.cvt64 {I})',f'(cvt64F {V[0]})',F64)
        if f=='sqrt': return T(f'(.sqrt64 {I})',f'(ExecFloat.Binary.sqrt {V[0]})',F64)
        if f=='fma': return T(f'(maIR f {I})',f'(ma f {" ".join(V)})',F64)
        if f=='mulE': return T(f'(mulEIR f {I})',f'(mulE f {" ".join(V)})',F64)
        if f=='lt': return T(f'(.lt64 {I})',f'(decide ({V[0]} < {V[1]}))',B)
        if f=='ult': return T(f'(.ult {I})',f'(decide ({V[0]}.toNat < {V[1]}.toNat))',B)
        if f=='eq': return T(f'(.eq {I})',f'(decide ({V[0]} = {V[1]}))',B)
        if f in('likely','unlikely'): return T(f"(.expect {I} {'true' if f=='likely' else 'false'})",V[0],B)
        if f=='ite': assert xs[0].ty==B and xs[1].ty==xs[2].ty,(xs[1].ty,xs[2].ty); return T(f'(.ite {I})',f'(if {V[0]} = true then {V[1]} else {V[2]})',xs[1].ty)
        raise Exception(f)
    def lean(s):
        ty=s.res.ty; tl=f'(.tup [{", ".join("."+x for x in ty)}])' if isinstance(ty,tuple) else '.'+ty
        dn=' × '.join([LT[x] for x in ty]+['Unit']) if isinstance(ty,tuple) else LT[ty]
        bi=' '.join(f'(v_{n} : Var Γ .{t})' for n,t in s.params); bv=' '.join(f'({n} : {LT[t]})' for n,t in s.params)
        pn=''.join(' '+x for x in s.argn())
        o=[f'/-- {s.doc} -/\ndef {s.name}T {s.pre} {bv} : {dn} :=\n'+'\n'.join(s.vlines)+f'\n  {s.res.val}\n']
        o.append(f'@[inherit_doc {s.name}T]\ndef {s.name}IR {s.pre} {bi} : Exp Γ {tl} :=\n'+'\n'.join(s.lines)+f'\n  {s.res.ir}\n')
        vs=' '.join(f'v_{n}' for n,_ in s.params); gs=' '.join(f'(ρ.get v_{n})' for n,_ in s.params)
        pf=[f'theorem {s.name}IR_eval {s.pre} {bi} (ρ : Env Γ) :\n    ({s.name}IR{pn} {vs}).evalP rwPool ρ = {s.name}T{pn} {gs} := by\n  unfold {s.name}IR {s.name}T']
        tac=mktac
        for l in s.lines:
            l=l.strip()
            if l.startswith('.note'): pf.append('  refine noteF ?_'); continue
            k,t,ns=s.prf.pop(0); pf.append(f'  refine {k} ({tac(t)}) fun {" ".join(ns)} => ?_')
        q=tac(s.res); pf.append('  '+q[3:]); o.append('\n'.join(pf)+'\n'); return '\n'.join(o)
    def lean2(s): # with a kernel: the program takes `KI`, the value `K`
        o=s.lean().split('\n\n'); n=s.name
        o[0]=o[0].replace(f'def {n}T ',f'def {n}T (f : Bool) (K : Ker64) (T : Tabs)')
        o[1]=o[1].replace(f'def {n}IR ',f'def {n}IR (f : Bool) (KI : Ker64IR) (T : Tabs)')
        o[2]=o[2].replace(f'theorem {n}IR_eval ',f'theorem {n}IR_eval {{f : Bool}} {{KI : Ker64IR}} {{K : Ker64}} (he : Ker64IR.Eval KI K) {{T : Tabs}}').replace(f'({n}IR ',f'({n}IR f KI T ',1).replace(f'= {n}T ',f'= {n}T f K T ',1)
        return '\n\n'.join(o)
    def argn(s):
        import re
        r=[]
        for m in re.finditer(r'\(([^():]*):',s.pre): r+=m[1].split()
        return r
