# Goucher’s CPS calculus

**Contents**

1. [Syntax and run-time values](#cps-01)
2. [World and declaration table](#cps-02)
3. [Environment and references](#cps-03)
4. [One machine step](#cps-04)
5. [Allocation and calls](#cps-05)
6. [Sets and external replies](#cps-06)
7. [Types and introduction rules](#cps-07)
8. [Column labels](#cps-08)
9. [The formula behind a declaration](#cps-09)
10. [Floor and reservation](#cps-10)
11. [Expansion and installation](#cps-11)
12. [Worked example](#cps-12)
13. [The remaining upper-bound proof](#cps-13)

<a id="cps-01" name="cps-01"></a>

## 1. Syntax and run-time values

A command $c$ reads references from slots and transfers control to another command.
$\Gamma\vdash^{d}_{V} c$ judges a command, while $U\in\mathsf{Val}_{I,V}(t)$ judges a run-time value of type $t$.

### Syntax

$$
\begin{aligned}
\text{Base types}\quad a,b &::= \bot \mid \mathsf{eqv}_s(u,v) \mid \mathsf{mem}(n,Y) \mid K(a) \mid \mathsf{proc}(a,b) \mid \mathsf{all}_s(F) \\
\text{Slot types}\quad t &::= a \mid \mathsf{marker}(Y,r,D) \qquad M^{D}_{Y}=\mathsf{marker}(Y,r,D) \\
\text{Commands}\quad c &::= \mathsf{call}(f,p,\vec x) \mid \mathsf{alloc}_t^e(\vec z,B,f.c) \mid \mathsf{allocBatch}^g(L,c) \\
&\phantom{{}::={}} \mid \mathsf{fresh}_D(Y,m.c_Y) \mid \mathsf{pack}_n(m,v,z.c) \mid \mathsf{unpack}_n(m,z,k) \\
&\phantom{{}::={}} \mid \mathsf{first}_Y(y,z.c_y) \mid \mathsf{next}_{R,x}(u,y,h,z.c_{y,h}).
\end{aligned}
$$

$I_s$ is the domain of sort $s\in\{N,S\}$ in the structure $I$.
Here $u,v\in I_s$, $n,x,y\in I_N$ and $Y\in I_S$, and the functions $F:I_s\to\mathsf{Ty}_r(I)$ and $D:I_N\to\mathsf{Ty}_r(I)$ take values of the same row $r$ throughout their respective domains.
$L$ is a finite allocation list.
The dot in $f.c$ or $z.c$ binds a new slot in the subsequent command $c$.

### Run-time values

Fix $I,V$.
Write $\mathsf{Val}(t)$ for Lean’s `Value I V t`, an inductive family over all $t$ with one constructor $\mathsf{record}$.
The natural numbers $i,\ell,g\in\mathbb N$ give the column index, logical address and upper bound on the stored grades, respectively.
Let $\Delta=[a_1,\cdots,a_m]$ and let $h$ certify $e_p\le g$ for every $p\in\mathsf{Param}(t)$.

$$
\frac{(U_j\in\mathsf{Val}(a_j))_{1\le j\le m}\qquad\bigl(\mathsf{Args}(t,p)\mathbin{\mathtt{++}}\Delta\vdash^{e_p}_{V} B_p\bigr)_{p\in\mathsf{Param}(t)}}{\mathsf{record}_t(i,\ell,\Delta,\vec U,g,\,p\mapsto(e_p,B_p),\,h)\ \in\ \mathsf{Val}(t)} .
$$

The left premise supplies the child values to store.
The right premise supplies the commands that may later be entered.
$\mathsf{Param}(t)$ indexes the legal calls, and $\mathsf{Args}(t,p)$ lists the types of the reference arguments for that call.
$\mathbin{\mathtt{++}}$ concatenates two lists.
A variable $x:t$ in the command context $\Gamma$ denotes a slot.
In environment $\rho$, $\rho(x)$ is its reference and $\bar\rho(x)=(\rho(x)).\mathsf{value}$ is the underlying record.

### Four abbreviations for installed records

Fix the column $i$ and the address $\ell$ in each equation.
In the first line also fix $\Delta,g,(e_p)_p,h$ from the rule above and put $B=(B_p)_p$.
$\varnothing$ is the body function on an empty domain, and $h_\varnothing$ proves its grade condition.

$$
\begin{aligned}
\mathsf{clos}_t^{i,\ell}(B,\vec U)&:=\mathsf{record}_t(i,\ell,\Delta,\vec U,g,\,p\mapsto(e_p,B_p),\,h),\\
\mathsf{key}_{r,D}^{i,\ell}(Y)&:=\mathsf{record}_{M^{D}_{Y}}(i,\ell,[],[],0,\varnothing,h_\varnothing),\\
\mathsf{tok}_n^{i,\ell}(M,W)&:=\mathsf{record}_{\mathsf{mem}(n,Y)}(i,\ell,[M^{D}_{Y},D(n)],[M,W],0,\varnothing,h_\varnothing),\\
\mathsf{receipt}_Y^{i,\ell}(y)&:=\mathsf{record}_{\mathsf{mem}(y,Y)}(i,\ell,[],[],0,\varnothing,h_\varnothing).
\end{aligned}
$$

Omitting the superscript $i,\ell$ or the type indices leaves them to be supplied by the context.
$\mathsf{clos}$ takes the bodies first and the captured values second.
Installation by $\mathsf{alloc}_t^e$ sets $e_p=g=e$ for every $p$, with $h$ witnessing reflexivity of $e\le e$.
The declaration table at the column of $\mathsf{key}(Y)$ also determines its family $(r,D)$.
$\mathsf{tok}_n(M,W)$ stores the marker $M$ for that declaration followed by the evidence $W:D(n)$.
$\mathsf{receipt}_Y(y)$ records a reply for the external name $Y$, with $y,Y$ as type indices.

### Example · A childless value and a value with two children

For $E=\mathsf{eqv}_N(0,0)$ we have $\mathsf{Param}(E)=\varnothing$.

Install $W=\mathsf{clos}_E(\varnothing,[])=\mathsf{record}_E(i,\ell,[],[],0,\varnothing,h_\varnothing)$ at grade $0$.
Let $M=\mathsf{key}(Y)$ be the marker for an internal declaration with $D(n)=E$.

$$
\begin{aligned}
\mathsf{tok}_0(M,W)&\in\mathsf{Val}(\mathsf{mem}(0,Y)) &\quad&\text{internal declaration, children }[M,W],\\
\mathsf{receipt}_P(0)&\in\mathsf{Val}(\mathsf{mem}(0,P)) &\quad&\text{external name }P\text{ replied }0\text{, children }[].
\end{aligned}
$$

For an internal name $Y$ the run-time `Valid` condition requires a membership record with a marker and an evidence field.
A receipt for the external name $P$ is installed at the step that receives the reply.

Lean definitions in [value constructor](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L26), [reference and environment](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L84), [installation](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredAllocation.lean#L60), [four record forms](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredAllocation.lean#L86).

<a id="cps-02" name="cps-02"></a>

## 2. World, declaration table, context and environment

Fix a structure $I$, a row cap $V$ and an injective name supply $\nu:\mathbb N\to I_S$.
A world $w$ (Lean’s `World`) contains a generated BMS matrix $A_w$, a map $\lambda_w:\mathbb N\to\mathbb N$ from column indices to logical addresses, an active index $q_w$ and a proof that $q_w$ lies in the matrix.
The corresponding fields are $A_w=w.\mathsf{matrix}$, $\lambda_w=w.\mathsf{labels}$ and $q_w=w.\mathsf{active}$. [Section 8](#cps-08) gives the initial labels and their copy rule.
$M_w$ is the column list of $A_w$, and $q_w$ is an index in that list, starting at $0$.
In the current instruction $(d,c)$, the code $c:\mathsf{Code}_{I,V}(\Gamma,d)$ and the environment $\rho\in\mathsf{Env}_{\nu,T,w,q_w}(\Gamma)$ share their context $\Gamma$.

$$
\langle w,T,\rho\mid c\rangle_{\Gamma}\hookrightarrow\langle w',T',\rho'\mid c'\rangle_{\Gamma'}.
$$

The references in $\rho'$ are accessible at the active column $q_{w'}$ of the new world $w'$.
[Section 4](#cps-04) gives the remaining fields and defines the transition arrow.
The $h$-th slot has its type in $\Gamma$ and its reference in $\rho$.
For instance, if $\Gamma=[m:M^{D}_{Y},z:\mathsf{mem}(n,Y),k:K(D(n))]$, the three slots refer to a marker, a token and a continuation, in that order.

### The table $T$ · Looking up a set declaration at column $i$

$T$ is a partial function from column indices to set declarations.
Lean writes this as $T:\mathbb N\to\mathsf{Option}(\mathsf{Recipe}(I))$.
For every $X$, $\mathsf{Option}(X)=\{\mathsf{none}\}\sqcup\{\mathsf{some}(x)\mid x\in X\}$.
If $T(i)=\mathsf{none}$, column $i$ has no set declaration, and if $T(i)=\mathsf{some}(\delta)$, the internal name $Y_i=\nu(i+1)$ has declaration $\delta$.

An element of $\mathsf{Recipe}(I)$ is a triple $\delta=(\Xi,\varphi,\eta)$.
Here $\Xi=[s_1,\cdots,s_h]$ lists the sorts of the parameters $u_1,\cdots,u_h$, and $\varphi(n,u_1,\cdots,u_h)$ is a source formula with one further distinguished number variable $n$.
$\eta$ assigns a value $\eta(u_l)\in I_{s_l}$ to each free parameter $u_l$ of the formula, while $\rho$ assigns a reference to each command slot.
We leave $n$ open for an input $b\in I_N$ and write $\eta[b]$ for the extended assignment.

$$
\mathsf{family}(\delta)=(r,D),\qquad r=\operatorname{rank}(\varphi),\qquad D(b)=\mathsf{readTy}(\varphi,\eta[b]).
$$

Storing $n=u$ with $\eta(u)=3$ gives $D(b)=\mathsf{eqv}_N(b,3)$.
The same formula with $u=5$ gives a different declaration.
The defining formula can have arbitrary logical complexity.
For example, $\varphi$ can have set quantifiers as in $\forall X\,\exists Z\,\psi(n,X,Z)$.
When compiling comprehension, the cap $V$ allows for the rank of $\varphi$. [Section 9](#cps-09) gives the translation for each connective and quantifier.

### How two transitions use the table

**Declaration $\mathsf{fresh}_D(Y,m.c_Y)$.**
Several recipes can yield the same $D$, so the evaluator takes a witness $\delta$ with $\mathsf{family}(\delta)=(r,D)$ from the existential clause of `SourcedWith`.
It obtains a vacant installation column $i$ beyond the columns of all internal names in $\eta$.

$$
T'=T[i\mapsto\delta],\qquad \Gamma'=(m\!:\!M^{D}_{Y_i})::\Gamma,\qquad \rho'=\rho[m\mapsto \mathsf{key}(Y_i)],\qquad c'=c_{Y_i}.
$$

**Opening a token $\mathsf{unpack}_n(m,z,k)$.**
$i$ is the declaration column of $\bar\rho(m)$, and $j$ is the active column before the step.
Write $(r,D)$ for the family of the caller’s marker and $(s,E)$ for that of the marker stored in the token.
Both markers name $Y$, so injectivity of $\nu$ forces their columns to be the same $i$.
There is only one entry at $T(i)$, so $(s,E)=(r,D)$.
This identifies the second child $W$ of the token as a value of $D(n)$.

$T'$ retains entries below $j$ and copies the declarations in $[i,j)$ into $[j,2j-i)$ with renamed set parameters.
Under the name permutation $\pi$, the copy $\widehat W$ of $W$ initially has type $\pi_*D(n)$.
Induction on the formula $\varphi$ in $T(i)$ shows that fixing the free set parameters in $\eta$ fixes $D(n)$.
They are external names or names of columns preceding $i$, so $\pi$ fixes them all.
Thus $\pi_*D(n)=D(n)$, and the original continuation $k$ accepts $\widehat W$.

$$
\Gamma'=[\kappa:K(D(n)),a:D(n)],\qquad \rho'=[\kappa\mapsto\bar\rho(k),a\mapsto\widehat W],\qquad c'=\mathsf{call}(\kappa,\star,[a]).
$$

Both formulas display $\rho'$ by the values to which its references point.
The evaluator determines the installation column $i$, declaration $\delta$ and active index $j$ before copying.
Both instructions have the singleton answer type `Unit`.
The $y$ of $\mathsf{first}$ and the $(y,h)$ of $\mathsf{next}$ are external replies.

**Note.** Carrying source formulas in the run-time table $T$ may feel unnatural. Whether the table can be eliminated is open in this presentation.

Lean definitions in [state](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L31), [recipe](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L19), [uniqueness](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L44), [formula for comprehension](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicComprehensionLeaf.lean#L140), [source condition](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L42), [choice of recipe](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L55), [installation column](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L92), [token family](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredLookup.lean#L28), [type after copying](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L119), [answers](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L31).

<a id="cps-03" name="cps-03"></a>

## 3. Reading a slot in the environment $\rho$

In $\Gamma=[x_0:t_0,\cdots,x_{m-1}:t_{m-1}]$, the name $x_h$ denotes the $h$-th slot.
$\rho$ assigns to each $x_h:t_h$ a reference $\rho(x_h)=(U_h,v_h,e_h)$.
A command uses its first component $\bar\rho(x_h)=U_h$.
Thus $x_h\mapsto U_h$ reads as an ordinary assignment of values to variables.
The BMS evaluator also carries a validity proof $v_h$ and a proof $e_h$ that this value is accessible at the current column.

### A value record and its two numbers

An element $U$ of $\mathsf{Val}_{I,V}(t)$ is a run-time value built by $\mathsf{record}_t$.
The record $U=\mathsf{record}_t(i,\ell,\Delta,\vec U,g,p\mapsto(e_p,B_p),h_g)$ stores column $i$, address $\ell$, child types $\Delta$, child values $\vec U$, grade bound $g$, call bodies $B_p$ of grades $e_p$, and a proof $h_g$ of every inequality $e_p\le g$.
Closures, markers, tokens and receipts are examples of this record.
Define $\operatorname{col}(\mathsf{record}_t(i,\ell,\Delta,\vec U,g,p\mapsto(e_p,B_p),h_g)):=i$.
Its first field is a column **index** starting at $0$, while the column $M_w[i]$ itself is a list of natural numbers, one per row.
$w.\mathsf{labels}(i)$ gives the logical address attached to that column.
The constructor accepts any natural number $i$, and the ancestry condition on a reference ensures that $i$ is in the actual matrix.

### Strict ancestry $i\prec^w_r q$ at row $r$

$P_r^w(q)$ denotes the immediate parent of column $q$ at row $r$, when it exists.
$i\prec^w_r q$ means that one or more applications of $P_r^w$ starting at $q$ reach $i$.
At row $0$ take the rightmost earlier column whose entry is smaller than the entry at $q$.
At row $r+1$ restrict the candidates to the strict row-$r$ ancestors of $q$, comparing the entries at row $r+1$.
If no candidate qualifies, this row has no parent.

| Column $j$ | $0$ | $1$ | $2$ | $3$ |
| --- | --- | --- | --- | --- |
| Entry at row $0$ | $0$ | $1$ | $2$ | $2$ |
| Parent $P_0^w(j)$ | none | $0$ | $1$ | $1$ |

Starting at $q=3$, the parent chain visits $3,1,0$.
Thus $1\prec^w_0 3$ and $0\prec^w_0 3$, while $2\not\prec^w_0 3$.

### Validity $\mathsf{Valid}$ and live references $\mathsf{Ref}$

In the record above let $\Delta=[a_1,\cdots,a_b]$, with $U_j$ of type $a_j$.
$|a|$ is the row index of type $a$.
For example, $|\mathsf{eqv}_s(u,v)|=0$ and $|\mathsf{marker}(Y,r,D)|=r+2$.
$\mathsf{Valid}$ is inductive in the children of a record and has the following single introduction rule.

$$
\frac{w.\mathsf{labels}(i)=\ell\quad \mathsf{Shape}_{\nu,T}(t,i,\Delta)\quad \bigl(\mathsf{Valid}_{\nu,T,w}(U_j)\ \land\ \operatorname{col}(U_j)\prec^w_{|a_j|}i\bigr)_{1\le j\le b}}{\mathsf{Valid}_{\nu,T,w}(U)} .
$$

The predicate $\mathsf{Shape}$ is defined by three cases.

**Marker.** If $t=\mathsf{marker}(Y,r,D)$, then $Y=\nu(i+1)$, and there is a $\delta$ such that $T(i)=\mathsf{some}(\delta)$ and $\mathsf{family}(\delta)=(r,D)$.

**Membership.** If $t=\mathsf{mem}(n,Y)$, either $Y$ is external or $\Delta=[\mathsf{marker}(Y,s,E),E(n)]$ for some family $(s,E)$.
External means $Y\ne\nu(j+1)$ for every $j$.

**Other base types.** For $\bot,\mathsf{eqv},K,\mathsf{proc},\mathsf{all}$, the predicate $\mathsf{Shape}$ always holds.

An element of $\mathsf{Ref}_{\nu,T,w,q}(t)$ is a triple $(U,v,e)$ consisting of $U\in\mathsf{Val}_{I,V}(t)$, $v:\mathsf{Valid}_{\nu,T,w}(U)$ and $e:\operatorname{col}(U)\prec^w_{|t|}q$.
Within $v$, following the parent relation for a child’s type from column $i$ must reach the child’s column.
For $e$, following the relation at row $t$ from $q$ must reach $i$.
In the current environment $q=q_w$.

$$
\rho\in\mathsf{Env}_{\nu,T,w,q}(\Gamma)=\prod_{t\in\mathsf{Tag}(I)}\bigl(\mathsf{Var}(\Gamma,t)\to\mathsf{Ref}_{\nu,T,w,q}(t)\bigr)\ \cong\ \prod_{h<m}\mathsf{Ref}_{\nu,T,w,q}(t_h).
$$

Here $\mathsf{Var}(\Gamma,t)=\{h<m\mid t_h=t\}$.

### Example · Slot $0$, record column $1$, active column $3$

Take $\Gamma=[x:\mathsf{eqv}_N(0,0)]$ and, in the table above, set $q=3$ and $w.\mathsf{labels}(1)=17$.
Place at column $1$ and address $17$ a grade-$0$ equality record $U$ with no children or call bodies.
The shape condition $\mathsf{Shape}$ holds and there are no children to check, so the address equation yields $v:\mathsf{Valid}_{\nu,T,w}(U)$.
The equality type has row $0$ and $P_0^w(3)=1$, giving $e:1\prec^w_0 3$.
Setting $\rho(x)=(U,v,e)$ defines an environment for this one-slot context.
A valid record of the same type at column $2$ cannot serve as $x$ here, because $2\not\prec^w_0 3$.

Lean definitions in [slots](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCode.lean#L5), [row indices](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptor.lean#L17), [records and columns](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L26), [world](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L16), [parents and ancestry](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L194), [shape and validity](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L55), [references and environments](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredValue.lean#L84).

<a id="cps-04" name="cps-04"></a>

## 4. One step of the Lean evaluator

### The fields of a state

In field order, Lean’s `State` is the following tuple.

$$
s=(w,T,\tau,\Gamma,(d,c),\rho,F,h_F,a_\ast).
$$

$w$ is the world and $T$ is the declaration table.
$\tau\in\mathsf{Prefix}_{\nu}(T)$ records a history from the empty table to $T$ by retention, declaration or copying.
$(d,c)$ is the current command of grade $d$, and $\rho$ interprets the slots of $\Gamma$ in world $w$.
$F\in\mathbb N$ is the current local fuel, $h_F$ proves $d\le F$, and $a_\ast\in\mathbb N$ is the logical address for the next new record.
The command rules abbreviate the state by $\langle w,T,\rho\mid c\rangle_{\Gamma}$ and specify the new fuel and address below each equation.
Even if abbreviated further to $\langle T,\rho\mid c\rangle$, the type of $\rho$ still depends on $w$ and its active column.
$\mathsf{fresh}$ extends $\tau$ by a declaration, $\mathsf{unpack}$ by a copy, and each other instruction by a retention entry.
$h'_F$ proves $d'\le F'$ for the successor grade $d'$ and fuel $F'$.

### How many BM4 expansions make one machine step?

$A'\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A$ is Lean’s `GeneratedStrictDescent` on generated matrices.
There is a finite sequence $A=A_0,A_1,\cdots,A_k=A'$ with $k\ge1$ in which each $A_{j+1}$ is a BM4 expansion of $A_j$ at some index and $A_{j+1}\ne A_j$.
A `Step` contains the successor state $s'$ and proofs of the following three properties.

$$
A_{w'}\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w,\qquad q_w\le q_{w'},\qquad \forall i<q_w\ \forall\delta\ \bigl(T(i)=\mathsf{some}(\delta)\ \Rightarrow\ T'(i)=\mathsf{some}(\delta)\bigr).
$$

The first compares entire matrices and the second compares the active column **indices**.
The third preserves previously occupied declaration slots before the old active column.

### Which state comes next?

The evaluator `fetch` takes a `Linked` state $S$ that equips $s$ with additional data.
These include a fuel chain of ancestors at row $H$, evidence backing the grades of stored values and a source condition on the code and stored bodies.
Let $h_{\mathrm{wf}}$ prove well-foundedness of matrix descent, $h_H$ prove $V<H$, and $h_P$ certify that the designated set name $P$ is external.
Writing $\mathsf{Answer}(c)$ for the type of legal answers, a step along a run has the following form.

$$
E=\mathsf{fetch}(h_{\mathrm{wf}},h_H,h_P,S),\qquad S\xrightarrow{\alpha}E.\mathsf{resume}(\alpha)\quad(\alpha\in\mathsf{Answer}(c)).
$$

$E$ fixes the new world $w'$ and its descent proof before receiving a reply, so every $\alpha$ continues in the same $w'$.
For six internal instructions $\mathsf{Answer}(c)=\{\star\}$, while $\mathsf{first}$ and $\mathsf{next}$ use the replies in [section 6](#cps-06).
An unlabelled arrow below uses the unique answer $\star$.

### How a call changes the matrix

First cut the suffix strictly to the right of the active column by index-$0$ expansions.
If the highest row at which the active column has a parent and that parent are the desired row and binder, expand at index $g+2$ for stored grade $g$.
Otherwise expose the current parent with a preparatory call of grade $0$ and repeat.
Well-founded induction on matrices proves the existence of this finite sequence.

The matrix in [section 3](#cps-03) illustrates the geometric operation `callFromEdge`.
Its inputs are a world $w$ with active column $q_w=3$, the row-$0$ ancestry witness $1\prec^w_0 3$ and the stored grade $g=0$.
The parent of column $3$ at row $0$ is exactly $1$ and this is the highest row, so the target is exposed immediately.

$$
M_w=(0,1,2,\mathbf{2}),\qquad M_{w'}=\operatorname{expand}(M_w,2)=(0,1,2,\mathbf{1},2,1,2),\qquad q_{w'}=3 .
$$

Each number in parentheses is a column, and boldface marks the active column.
BM4 removes the last column and uses three copies of the block $(1,2)$ at columns $1,2$.
The index $3$ stays fixed, its entry changes from $2$ to $1$, and the whole matrix makes one strict descent. Here $\lambda_{w'}(3)=\lambda_w(1)$ ([section 8](#cps-08)).

Lean definitions in [world](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L16), [state and step](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L31), [strict descent](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/WellFoundedness.lean#L28), [placement](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledExecution.lean#L26), [linked states](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L26), [runs](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L77), [well-founded exposure](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L56), [call index](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/OpenRowInvocation.lean#L11), [BM4 expansion](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L249).

<a id="cps-05" name="cps-05"></a>

## 5. One-step evaluation · Allocation and calls

Read the environment at $q_w$ on the left and at $q_{w'}$ on the right.
In $\rho[z\mapsto U]$ the new slot $z$ has value $U$ and the old slots retain the values given by $\bar\rho$.
The evaluator also constructs proofs that these are valid references in the new world.

### The world for installation of one record

For $\mathsf{alloc},\mathsf{fresh},\mathsf{pack},\mathsf{first},\mathsf{next}$, `prepareOne` first takes the input world $w$ to a world $u$ with one reserved column.
Write $i$ for that column and $q_u$ for the active column of this world.
The reservation provides $i\prec^u_r q_u$ at the required row.
If the next address in the old state is $a_\ast$, installation gives the following world.

$$
A_u\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w,\qquad A_{w'}=\operatorname{expand}(A_u,0),\qquad \lambda_{w'}=\lambda_u[i\mapsto a_\ast],\qquad q_{w'}=q_u .
$$

Installation performs one expansion of index $0$ on the reserved matrix.
The first two fields of the new record are $i$ and $a_\ast$.
The requested column floor is usually $0$, and [section 6](#cps-06) gives the choice for $\mathsf{fresh}$.

### Single allocation $\mathsf{alloc}$

Put $\Gamma_f=(f:t)::\Gamma$ and $U=\mathsf{clos}_t^{i,a_\ast}(B,\bar\rho(\vec z))$.
$w'$ is the world after installation at row $r=|t|$.

$$
\langle w,T,\rho\mid \mathsf{alloc}_t^e(\vec z,B,f.c)\rangle_{\Gamma}\hookrightarrow\langle w',T,\rho[f\mapsto U]\mid c\rangle_{\Gamma_f}.
$$

The selected captured values are stored in $U$.
The new fuel is $F-1$ and the next address is $a_\ast+1$.

### Call $\mathsf{call}$

Suppose $\rho(f)=(U,v,e_f)$ with $U=\mathsf{clos}_t(B,\vec U)$.
Let $g$ be the stored grade of $U$ and $(d_p,B_p)$ the graded body at index $p$.
$w'$ is the world returned by `callFromEdge` on $w$, the ancestry proof $e_f$ and grade $g$.
Write $\Delta$ for the captured type list of $U$ and put $\Gamma_B=\mathsf{Args}(t,p)\mathbin{\mathtt{++}}\Delta$.

$$
\langle w,T,\rho\mid \mathsf{call}(f,p,\vec x)\rangle_{\Gamma}\hookrightarrow\langle w',T,\bar\rho(\vec x)\mathbin{\mathtt{++}}\vec U\mid B_p\rangle_{\Gamma_B}.
$$

The active index satisfies $q_{w'}=q_w$, and the matrices satisfy $A_{w'}\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w$.
The actual arguments and captures are accessible at their respective rows from the new active column.
The new fuel is $g$ and the proof of $d_p\le g$ is stored in $U$.
The next address is $a_\ast$.

### Batch allocation $\mathsf{allocBatch}$

Let $m$ be the length of $L$.
Using a fuel chain of length $g+1$, `fork` reserves $m$ columns in a world $u$, then `Batch.execute` installs in list order up to the final world $w'$.
Each entry reads captures from the preceding environment and uses successive addresses $a_\ast,a_\ast+1,\cdots,a_\ast+m-1$.
At entry $j$, $\Gamma_{j+1}=(f_j:t_j)::\Gamma_j$, and its new slot stores the body $B_j$ and captures $\overline{\rho_j}(\vec z_j)$.

$$
\langle w,T,\rho\mid \mathsf{allocBatch}^g(L,c)\rangle_{\Gamma}\hookrightarrow\langle w',T,\rho_m\mid c\rangle_{\Gamma_m}.
$$

$\Gamma_m,\rho_m$ are the context and environment after allocation.
The new fuel is $g$ and the next address is $a_\ast+m$.
If $m=0$, then $\Gamma_m=\Gamma$ and the slot values agree, while reservation still gives $A_u\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w$ and $w'=u$.

### A two-step example

Suppose $\bar\rho(v)=W:b$, $\bar\rho(k)=J:K(b)$ and $B_\star=\mathsf{call}(j,\star,[x])$.
Put $C=\mathsf{call}(f,\star,[v])$, $\Gamma_f=(f:K(b))::\Gamma$ and $\Delta_B=[x:b,j:K(b)]$.
The first step installs $U=\mathsf{clos}_{K(b)}(B,[J])$, capturing $J$, and the second enters its body with argument $W$.

$$
\begin{aligned}
\langle w_0,T,\rho\mid \mathsf{alloc}_{K(b)}^0([k],B,f.C)\rangle_{\Gamma} &\hookrightarrow \langle w_1,T,\rho[f\mapsto U]\mid C\rangle_{\Gamma_f}\\
&\hookrightarrow \langle w_2,T,[x\mapsto W,j\mapsto J]\mid \mathsf{call}(j,\star,[x])\rangle_{\Delta_B}.
\end{aligned}
$$

The two steps give $A_{w_2}\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_{w_1}\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_{w_0}$, with $q_{w_2}=q_{w_1}$ on the second step.

Lean definitions in [reservation and dispatch](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L60), [installing an address](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicAllocation.lean#L39), [single allocation](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredExecution.lean#L34), [call entry](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L89), [call environment](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L58), [batch allocation](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenBatch.lean#L37), [sequential installation](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFuelAllocation.lean#L221).

<a id="cps-06" name="cps-06"></a>

## 6. One-step evaluation · Sets and external replies

### Declaration $\mathsf{fresh}$ and packing $\mathsf{pack}$

$\mathsf{fresh}_D$ uses its source condition to choose a declaration $\delta=(\Xi,\varphi,\eta)$ with $\mathsf{family}(\delta)=(r,D)$.
Its column floor is $\mathsf{sourceWidth}(\tau,\eta,[])$. [Sections 10](#cps-10)–[12](#cps-12) define the floor, reservation and witnesses.
The resulting vacant column $i$ lies beyond every internal name occurring among the parameters of $\eta$.
$w'$ is the world after installation at row $r+2$, and $Y_i=\nu(i+1)$.
Put $M=\mathsf{key}^{i,a_\ast}_{r,D}(Y_i)$ and $\Gamma_m=(m:M^{D}_{Y_i})::\Gamma$.

$$
\langle w,T,\rho\mid \mathsf{fresh}_D(Y,m.c_Y)\rangle_{\Gamma}\hookrightarrow\langle w',T[i\mapsto\delta],\rho[m\mapsto M]\mid c_{Y_i}\rangle_{\Gamma_m}.
$$

For $\mathsf{pack}_n$ the world $w'$ is obtained by installation at row $0$.
The new token is $Z=\mathsf{tok}_n^{i,a_\ast}(\bar\rho(m),\bar\rho(v))$ and the context is $\Gamma_z=(z:\mathsf{mem}(n,Y))::\Gamma$.

$$
\langle w,T,\rho\mid \mathsf{pack}_n(m,v,z.c)\rangle_{\Gamma}\hookrightarrow\langle w',T,\rho[z\mapsto Z]\mid c\rangle_{\Gamma_z}.
$$

For both commands $F'=F-1$ and $a_\ast'=a_\ast+1$.

### Opening a token $\mathsf{unpack}$

Let $i$ be the column of marker $m$, $\zeta$ the column of token $z$ and $j=q_w$ the incoming active index.
The two references and the child edge of the token give $i<\zeta<j$.
`fromEdge` uses the marker’s ancestry proof and the incoming world to obtain $w'$ and the copy position.
After exposing the marker and removing the suffix to the right of $j$, write $\widetilde A$ for the prepared matrix.
In the witness built by `fromRoute`, `openToken` passes grade $0$ and `atPivot` adds $1$, giving $A_{w'}=\operatorname{expand}(\widetilde A,3)$.
The final expansion copies $[i,j)$, a block of length $b=j-i$.
The active column moves to the copy of the token at $q_{w'}=\zeta+b$. This active index follows from the relocation fields of `Opened` itself.

Uniqueness of the declaration in [section 2](#cps-02) identifies the family $D$ of the second child $W:D(n)$ with the caller’s family.
For $i\le l<j$ the name permutation $\pi$ exchanges $Y_l$ and $Y_{l+b}$.
To form $\widehat W$, rename the code and children in $W$ and shift the column indices in the copied block by $b$.
$T'$ keeps $T(l)$ for $l<j$, sets $T'(l+b)=\pi_*T(l)$ for $i\le l<j$, and is vacant for $l\ge j+b$.
Here $\pi_*$ renames the assignment in a declaration and takes vacant entries to vacant entries.
Put $\Gamma_o=[\kappa:K(D(n)),a:D(n)]$ and $\rho_o=[\kappa\mapsto\bar\rho(k),a\mapsto\widehat W]$.

$$
\langle w,T,\rho\mid \mathsf{unpack}_n(m,z,k)\rangle_{\Gamma}\hookrightarrow\langle w',T',\rho_o\mid \mathsf{call}(\kappa,\star,[a])\rangle_{\Gamma_o}.
$$

The copied value $\widehat W$ still has type $D(n)$.
The new fuel is $0$ and the next address is $a_\ast$.
The $\mathsf{call}$ on the right executes in the following step.

### External receipts for $\mathsf{first}$ and $\mathsf{next}$

Let $P$ be the designated external name.
Before the reply, `prepare` fixes the receipt’s column $i$ at row $0$ and the world $w'$.
It uses the single reservation and installation in [section 5](#cps-05).
For each reply $y$ set $U_y=\mathsf{receipt}_P^{i,a_\ast}(y)$, $\Gamma_y=(z:\mathsf{mem}(y,P))::\Gamma$ and $\rho_y=\rho[z\mapsto U_y]$.

$$
\begin{aligned}
\langle w,T,\rho\mid \mathsf{first}_P(y,z.c_y)\rangle_{\Gamma} &\xrightarrow{y}\langle w',T,\rho_y\mid c_y\rangle_{\Gamma_y},\\
\langle w,T,\rho\mid \mathsf{next}_{R,x}(u,y,h,z.c_{y,h})\rangle_{\Gamma} &\xrightarrow{(y,h)}\langle w',T,\rho_y\mid c_{y,h}\rangle_{\Gamma_y}.
\end{aligned}
$$

A reply to $\mathsf{first}$ is a number $y\in I_N$.
$\mathsf{next}$ needs an existing slot $u:\mathsf{mem}(x,P)$ and accepts a pair $y\in I_N$ and $h:R(y,x)$.
The proof $h$ selects a branch, and the receipt has no children.
An empty answer type gives no outgoing execution step.
Both rules set the new fuel to the grade of the chosen branch and the next address to $a_\ast+1$.

The rule-sheet format follows [Dreyer, Neis and Birkedal (2012), Fig. 1, p. 482](https://people.mpi-sws.org/~dreyer/papers/stslr/journal.pdf#page=6).
Lean definitions in [packing and declaration](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredExecution.lean#L38), [token opening](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredTransfers.lean#L94), [the last expansion](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicUnpackGeometry.lean#L67), [name exchange](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCopyNames.lean#L201), [copying the table](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L79), [common world](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledReply.lean#L48), [reply branch](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledReply.lean#L74).

<a id="cps-07" name="cps-07"></a>

## 7. Reference types and command introduction rules

$\Gamma\vdash^{d}_{V} c$ corresponds to `c : Code I V Γ d`.
In proof-theoretic terms, $c$ witnesses a sequent with empty succedent.
$V$ bounds the type rows throughout the code, and $d$ is the construction grade of this command.

### Calling conventions for a reference of type $t$

| Slot type $t$ | Row $\lvert t\rvert$ | External parameter $p:\mathsf{Param}(t)$ | Reference slots $\mathsf{Args}(t,p)$ |
| --- | --- | --- | --- |
| $\bot$ | $0$ | $\star$ | $[\,]$ |
| $\mathsf{eqv}_s(u,v)$ | $0$ | $p:\mathsf{PLift}(u\ne v)$ | $[\,]$ |
| $\mathsf{mem}(n,Y)$ | $0$ | $\varnothing$ | no such $p$ |
| $K(a)$ | $\lvert a\rvert+1$ | $\star$ | $[a]$ |
| $\mathsf{proc}(a,b)$ | $\max(\lvert a\rvert,\lvert b\rvert+1)+1$ | $\star$ | $[a,K(b)]$ |
| $\mathsf{all}_s(F)$ | $r+2$ | $p\in I_s$ | $[K(F(p))]$ |
| $M^{D}_{Y}$ | $r+2$ | $\varnothing$ | no such $p$ |

$\star$ is the unique inhabitant of the unit type.
An inhabitant of $\mathsf{PLift}(u\ne v)$ wraps a proof of $u\ne v$ in the metatheory.
$[\,]$ means that a call takes no reference arguments.
$\mathsf{Ord}(t)$ holds when the outer constructor of $t$ is one of $\bot,\mathsf{eqv},K,\mathsf{proc},\mathsf{all}$.

### Contexts and typing · $\Gamma\vdash^{d}_{V} c$

Write $\Gamma::=[\,]\mid(x:t)::\Gamma$, with $\Gamma(x)=t$ denoting lookup of the type at the given slot.
$\Gamma(\vec x)=\Delta$ means that $\vec x$ selects slots whose types, in order, form $\Delta$.
Below $A_p=\mathsf{Args}(t,p)$, and the premise for $B_p$ is required for every $p:\mathsf{Param}(t)$.

$$
\dfrac{\begin{gathered}\Gamma(f)=t \qquad p:\mathsf{Param}(t) \qquad \Gamma(\vec x)=A_p \qquad \lvert t\rvert\le V\end{gathered}}{\Gamma\vdash^{d}_{V} \mathsf{call}(f,p,\vec x)}
$$

$$
\dfrac{\begin{gathered}\mathsf{Ord}(t) \quad \lvert t\rvert\le V \quad e\le d \quad \Gamma(\vec z)=\Delta \\ \forall p\quad A_p\mathbin{\mathtt{++}}\Delta\vdash^{e}_{V} B_p \qquad (f\!:\!t)::\Gamma\vdash^{d}_{V} c\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{alloc}_t^e(\vec z,B,f.c)}
$$

For a batch put $\Gamma_0=\Gamma$, $\Gamma_{i+1}=(f_i\!:\!t_i)::\Gamma_i$ and $A_{i,p}=\mathsf{Args}(t_i,p)$.
The second premise line ranges over $i<m$ and $p:\mathsf{Param}(t_i)$.

$$
\dfrac{\begin{gathered}g\le d \qquad \forall i<m\quad \bigl(\mathsf{Ord}(t_i)\ \land\ \lvert t_i\rvert\le V\ \land\ e_i\le g\ \land\ \Gamma_i(\vec z_i)=\Delta_i\bigr) \\ \forall i,p\quad A_{i,p}\mathbin{\mathtt{++}}\Delta_i\vdash^{e_i}_{V} B_{i,p} \qquad \Gamma_m\vdash^{g}_{V} c\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{allocBatch}^g(L,c)}
$$

For the set instructions abbreviate $M=M^{D}_{Y}$ and $\mu_Y(n)=\mathsf{mem}(n,Y)$.

$$
\dfrac{\begin{gathered}r+2\le V \\ \forall Y\in I_S\quad(m\!:\!M^{D}_{Y})::\Gamma\vdash^{d}_{V} c_Y\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{fresh}_D(Y,m.c_Y)}
$$

$$
\dfrac{\begin{gathered}r+2\le V \quad \Gamma(m)=M \quad \Gamma(v)=D(n) \\ (z\!:\!\mu_Y(n))::\Gamma\vdash^{d}_{V} c\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{pack}_n(m,v,z.c)}
$$

$$
\dfrac{\begin{gathered}r+2\le V \qquad \Gamma(m)=M \qquad \Gamma(z)=\mu_Y(n) \qquad \Gamma(k)=K(D(n))\end{gathered}}{\Gamma\vdash^{d}_{V} \mathsf{unpack}_n(m,z,k)}
$$

$$
\dfrac{\begin{gathered}\forall y\in I_N\quad(z\!:\!\mu_Y(y))::\Gamma\vdash^{d}_{V} c_y\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{first}_Y(y,z.c_y)}
$$

$$
\dfrac{\begin{gathered}\Gamma(u)=\mu_Y(x) \\ \forall y\in I_N\ \forall h:R(y,x)\quad(z\!:\!\mu_Y(y))::\Gamma\vdash^{d}_{V} c_{y,h}\end{gathered}}{\Gamma\vdash^{d+1}_{V} \mathsf{next}_{R,x}(u,y,h,z.c_{y,h})}
$$

The bodies selected by $Y,y,h,p$ form families in the metatheory.
For instance, $Y$ in the declaration rule ranges over all set names, and each branch of $\mathsf{fresh}$ gains one reference slot $m$.
The source condition supplies the recipe $\delta$ for $\mathsf{fresh}$ and restricts where and for which relation $\mathsf{first},\mathsf{next}$ may be used.

From Lean revision `fd800ec`, see [types and calls](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicQuantified.lean#L18), [batches and the eight commands](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptor.lean#L30), [source condition](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L29).

<a id="cps-08" name="cps-08"></a>

## 8. The logical address of a column

A copied value may occupy a different physical column.
The decoration $\lambda_w$ allows the evaluator to read the same address $\ell$ from the copied record.
In $w=(A_w,\lambda_w,q_w,h_w)$ the function $\lambda_w:\mathbb N\to\mathbb N$ is a separate field, so the same matrix admits different address assignments.
For a valid record $U=\mathsf{record}_t(i,\ell,\cdots)$ the definition gives $\lambda_w(i)=\ell$.
Two columns can have the same address.

### Initialization, truncation, copying and installation

To start a closed command of grade $d$ and cap $V$, set $H=V+1$, $F=d$, $q_w=d$ and $a_\ast=0$, with empty $T,\Gamma,\rho$.
The two columns of $\operatorname{seed}(h)$ consist of $h$ zeros and $h$ ones, respectively.

$$
A_w=\operatorname{expand}(\operatorname{seed}(V+3),d+1),\qquad \lambda_w(x)=0\quad(x\in\mathbb N).
$$

When preparing a call, truncate strictly to the right of the active column $j$ using the current label map.
Let $m$ be the highest row at which the last remaining column $j$ has a parent, let $b$ be that parent and put $L=j-b>0$.
In one block-copy expansion the following equations give the origin of a new column and its logical address.

$$
\theta_{b,L}(x)=\begin{cases}x & x<b,\\ b+((x-b)\bmod L) & x\ge b,\end{cases}\qquad \lambda_{\mathrm{new}}(x)=\lambda_{\mathrm{old}}(\theta_{b,L}(x)).
$$

The domain is all natural numbers. The length of the new matrix determines which indices denote actual columns.
During repeated preparatory expansions apply the formula to the immediately preceding label map at each copy.
Installing address $a_\ast$ at column $i$ in the reserved world $u$ sets $A_{w'}=\operatorname{expand}(A_u,0)$, $q_{w'}=q_u$ and $\lambda_{w'}=\lambda_u[i\mapsto a_\ast]$.
$\mathsf{alloc}$, $\mathsf{fresh}$, $\mathsf{pack}$, $\mathsf{first}$ and $\mathsf{next}$ use this installation once. A batch applies it in list order. Calls and token opening carry old addresses through copying.

### Matrix entries and addresses in the same copy

At expansion index $k$, retain the columns before $b$ and concatenate copies $t=0,\cdots,k$ of $[b,j)$.
At row $s$ of a column copied from $y\in[b,j)$, add $t(M[j,s]-M[b,s])$ to the old entry exactly when $s<m$ and either $y=b$ or $b\prec_s y$.
Subtraction in the parentheses is natural-number subtraction. All other entries retain their values.
A last column with no parent is deleted, and the empty matrix stays empty. Finally trim all trailing rows that are zero in every column.
For the call in [section 4](#cps-04), $b=1,j=3,L=2$. Write $\ell_s=\lambda_w(s)$.

$$
\begin{aligned}
M_{w'}&=(0,1,2,\mathbf{1},2,1,2),\\
(\lambda_{w'}(x))_{x<7}&=(\ell_0,\ell_1,\ell_2,\underline{\ell_1},\ell_2,\ell_1,\ell_2).
\end{aligned}
$$

In particular, substituting $\lambda_w(1)=17$ from [section 3](#cps-03) gives $\lambda_{w'}(3)=17$ at the new active column.
In $\mathsf{unpack}$ the copied evidence retains its address, and the permutation $\pi$ of set names acts on the declarations and types.

[World](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L16), [initialWorld](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L29), [copyBlock / expand](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L230), [origin](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/CopiedOpening.lean#L9), [copyColumns](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/CopiedOpening.lean#L113), [worldAt](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L107), [Site.install](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicAllocation.lean#L39), [Opened](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicUnpackGeometry.lean#L11).

<a id="cps-09" name="cps-09"></a>

## 9. The formula behind a fresh declaration

The typing rule takes $D:I_N\to\mathsf{Ty}_r(I)$ and a branch $c_Y$ for every $Y\in I_S$.
The evaluator also requires evidence that $D$ comes from a formula. This evidence belongs to a separate predicate on the command tree.

### Reading a formula as a type

Write $[A]_\eta=\mathsf{readTy}(A,\eta)$, $N(a)=\mathsf{proc}(a,\bot)$ and $C(a,b)=N(\mathsf{proc}(a,N(b)))$.
In the table $a=[A]_\eta$, $b=[B]_\eta$, and $\bar t$ denotes the value of the source term $t$ under $\eta$ in $I$.
In $G(x)=[A]_{\eta\langle x\rangle}$ the assignment $\eta\langle x\rangle$ gives $x$ to the newly bound variable.

| $Q$ | $[Q]_\eta$ | $Q$ | $[Q]_\eta$ |
| --- | --- | --- | --- |
| $\bot$ | $\bot$ | $\top$ | $\mathsf{proc}(\bot,\bot)$ |
| $t=u$ | $\mathsf{eqv}_s(\bar t,\bar u)$ | $t\in u$ | $\mathsf{mem}(\bar t,\bar u)$ |
| $\neg A$ | $N(a)$ | $A\to B$ | $\mathsf{proc}(a,b)$ |
| $A\land B$ | $C(a,b)$ | $A\lor B$ | $\mathsf{proc}(N(a),N(N(b)))$ |
| $A\leftrightarrow B$ | $C(\mathsf{proc}(a,b),\mathsf{proc}(b,a))$ |  |  |
| $\forall x^s A$ | $\mathsf{all}_s(G)$ | $\exists x^s A$ | $N(\mathsf{all}_s(x\mapsto N(G(x))))$ |

Applying the row rules in [section 7](#cps-07) gives $\operatorname{rank}(A)=|[A]_\eta|$, independent of the assignment.
For a recipe $\delta=(\Xi,\varphi,\eta)$, the assignment $\eta[n]$ gives $n$ to the distinguished free number variable, so $\mathsf{family}(\delta)=(\operatorname{rank}(\varphi),n\mapsto[\varphi]_{\eta[n]})$.
For example, take $\varphi(n;Y)=\forall X\,(n\in X\to n\in Y)$.

$$
D(k)=\mathsf{all}_S\bigl(X\mapsto\mathsf{proc}(\mathsf{mem}(k,X),\mathsf{mem}(k,\eta(Y)))\bigr).
$$

The membership types have row $0$, the procedure has row $2$, the type $D(k)$ has row $4$, and the marker for this declaration has row $6$.
The width calculation uses the value of the free parameter $Y$. The bound $X$ ranges over call indices.

### The exact source condition

Write $S(c)=\mathsf{SourcedWith}(\mathrm{Permits}(P,R),c)$ for external name $P$ and permitted comparison $R$.

$$
S(\mathsf{fresh}_D(Y,m.c_Y))\ \Longleftrightarrow\ (\exists\delta\in\mathsf{Recipe}(I)\;\mathsf{family}(\delta)=(r,D))\ \land\ \forall Y\in I_S\;S(c_Y).
$$

For $\mathsf{call},\mathsf{unpack}$, $S$ holds outright. $\mathsf{alloc},\mathsf{allocBatch}$ require $S$ for every stored body and the successor, and $\mathsf{pack}$ requires it for the successor.
$\mathsf{first}_Y$ requires $Y=P$. The next instruction with relation $R'$ and slot name $Y$ requires $Y=P$ and $R'=R$. Both require $S$ for every legal reply branch.
The evaluator chooses a witness $\delta$ of the displayed existential. Different formulas or assignments can yield the same family.
A stored record is sourced when all its call bodies satisfy $S$ and every child record is sourced in turn. A $\mathtt{Linked}$ state requires this for all slots of the current environment.

[rank / readTy](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicQuantified.lean#L75), [Recipe / family](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L19), [Permits](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L31), [SourcedWith](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L42), [execute](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L55).

<a id="cps-10" name="cps-10"></a>

## 10. Choosing a floor and reserving a column

Suppose the state about to execute $\mathsf{fresh}_D$ has supplied a recipe $\delta=(\Xi,\varphi,\eta)$.
The installation column $i$ must be vacant in $T$, and every internal name in $\eta$ must come from a column strictly before $i$.

### The history bound and the free set parameters

Write $\ell(\tau)$ for the bound computed from the declaration history. In the copy case, $j$ is the last index and $L$ the block length.

$$
\begin{aligned}
\ell(\mathtt{empty})&=0,&\ell(\mathtt{retain}(\tau))&=\ell(\tau),\\
\ell(\mathtt{fresh}(\tau,i,\delta,\cdots))&=\max(\ell(\tau),i+1),&\ell(\mathtt{copy}(\tau,j,L,\cdots))&=j+L.
\end{aligned}
$$

Every $i\ge\ell(\tau)$ satisfies $T(i)=\mathsf{none}$. Copying retains the old table below $j$ and one additional copied block.
Let $E(\eta)$ list the values of all set-sort slots of $\Xi$ in order, and let $B$ list any additionally reserved names.
Write $Y_j=\nu(j+1)$ and choose a natural number $h$ witnessing the following condition.

$$
\forall X\in E(\eta)\mathbin{\mathtt{++}} B\ \forall j\in\mathbb N\ (X=Y_j\ \Longrightarrow\ j<h),\qquad \mathsf{sourceWidth}(\tau,\eta,B)=\max(\ell(\tau),h)+1.
$$

Injectivity gives at most one internal index per list entry, and the list is finite, so such an $h$ exists. Lean applies classical choice to this existence proof.
For $\mathsf{fresh}$ take $B=[]$ and floor $a=\mathsf{sourceWidth}(\tau,\eta,[])$. Then $i\ge a$ implies both vacancy and $j<i$ for every $Y_j\in E(\eta)$.

### The reservation used by the evaluator

A fuel chain of length $F$ at row $H>V$ with endpoint $q$ is a list $c_0,\cdots,c_{F-1}$ such that $c_s\prec_H^w c_t$ for $s<t$ and $c_s\prec_H^w q$ for every $s<F$.
The current grade satisfies $d+1\le F$, so the last point $b=c_{F-1}$ exists. Set $q=q_w$ and $o=\max(\ell(\tau),a)$, which here equals $a$.
The evaluator calls $\mathtt{prepareOne}$, which requests one slot from $\mathtt{fork}$. On the edge $b\prec_H^w q$, the latter selects a world $u$ and marks $p_0,\cdots,p_{o+1}$ satisfying these conditions.

$$
A_u\mathrel{\triangleleft_{\mathrm{BM4}}^{+}} A_w,\quad q\le p_s,\quad p_{o+1}=q_u,\quad q_u+3\le\#M_u,\quad s<t\ \Longrightarrow\ (\forall k<H\;p_s\prec_k^u p_t).
$$

Every $x<q$ keeps its old address and its parents at all rows. Each $p_s$ inherits the old $k$-ancestors of $q$ for $k<H$ and the old $k$-ancestors of $b$ for every $k$.
The installation column is $i=p_o$. Since $H>0$, the marks strictly increase and $p_o\ge o\ge a$. The cap $r+2\le V<H$ also gives $i\prec^u_{r+2}q_u$.
Thus $\mathtt{SourceAt}_{\nu,T}(i,r,D)$ consists of the recipe $\delta$, its family equation $\mathsf{family}(\delta)=(r,D)$, vacancy $T(i)=\mathsf{none}$, and a proof that $j<i$ for each $Y_j$ in $E(\eta)$.

[Prefix.limit / vacant](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L169), [parameters](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicMarkerParameters.lean#L36), [earlierBound / sourceWidth](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredAllocation.lean#L129), [Chain](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFuelAllocation.lean#L19), [prepareOne](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L60), [fork](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFuelAllocation.lean#L83), [Reserves](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCallReserve.lean#L13).

<a id="cps-11" name="cps-11"></a>

## 11. Building a reservation and installing the marker

### The world constructed in the reservation proof

As for a call in [section 4](#cps-04), cut to the right of $q$ and find the parent at the highest row of the last column.
Until the highest row and its parent are $(H,b)$, take a preparatory expansion of index $2$ at the current parent. Each preparation keeps $q$ and transforms the labels by the rule in [section 8](#cps-08).
Induction on strict matrix descent proves that exposure finishes. Let $\widetilde A$ be the final truncated matrix, $\widetilde\lambda$ its current labels and $L=q-b$.
The construction $\mathtt{atPivot}$ uses grade $1$ and padding $o+1$, so its expansion index is $1+(o+1)+2=o+4$.
Mark $s$ is the first column of copy $s+1$ of $[b,q)$, counting the original block as copy zero.

$$
\begin{aligned}
A_u&=\operatorname{expand}(\widetilde A,o+4), &\lambda_u&=\widetilde\lambda\circ\theta_{b,L},\\
p_s&=b+(s+1)L=q+sL\quad(0\le s\le o+1), & (i,q_u)&=(p_o,p_{o+1}).
\end{aligned}
$$

The first columns of successive copies form an ancestor chain at every row $k<H$. This is what makes the new marker readable from $q_u$.

### What the choice function specifies

In Lean, $\mathtt{fromRoute}$ proves $\mathtt{Nonempty}(\mathtt{Reserves})$, and $\mathtt{fromEdge}$ applies $\mathtt{Classical.choice}$ to this proof.
The display constructs a witness used in the existence proof. For the selected witness the guaranteed properties are the fields of $\mathtt{Reserves}$ in [section 10](#cps-10).
For example, changing a label beyond both the old $q$ and the new matrix length preserves every field. Thus the specification leaves freedom in the total map $\lambda_u$.
For $\mathsf{unpack}$, the record $\mathtt{Opened}$ specifies the labels and positions of relocated columns. The expansion at index $3$ in [section 6](#cps-06) constructs a witness.

### The successor for a fixed choice of data

Fix $\delta,u,(p_s)_s$, and set $i=p_o$, $Y_i=\nu(i+1)$. The following equations hold for every admissible choice.

$$
\begin{aligned}
A_{w'}&=\operatorname{expand}(A_u,0), &q_{w'}&=q_u, &\lambda_{w'}&=\lambda_u[i\mapsto a_\ast],\\
T'&=T[i\mapsto\delta], &Y_i&=\nu(i+1), &M&=\mathsf{key}^{i,a_\ast}_{r,D}(Y_i),\\
\Gamma'&=(m:M^{D}_{Y_i})::\Gamma, &\rho'&=\rho[m\mapsto M], &(d',c')&=(d,c_{Y_i}),\\
\tau'&=\mathtt{fresh}(\tau,i,\delta,\cdots), &F'&=F-1, &a'_\ast&=a_\ast+1.
\end{aligned}
$$

The two omitted witnesses prove vacancy of $T(i)$ and the bound $j<i$ for $\eta$. Old slots retain their values and are revalidated in $T',w'$.
From $d+1\le F$ obtain $h'_F:d\le F-1$. The first $F-1$ points of the fuel chain remain available at the new endpoint.

[exposure](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L56), [atPivot](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCallReserve.lean#L26), [fromEdge](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCallReserve.lean#L64), [laterActive](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L256), [padded](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicGeometry.lean#L320), [fresh / extend](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredAllocation.lean#L116), [dispatch](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredExecution.lean#L47), [Opened](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicUnpackGeometry.lean#L11).

<a id="cps-12" name="cps-12"></a>

## 12. A fresh declaration worked through

Take the standard structure, set $V=2$, $H=3$, $P=\nu(0)$, and choose the empty permitted comparison $R=\varnothing$.
Put $D(n)=\mathsf{eqv}_N(n,n)$, so $r=0$ and the marker row is $2$. The following command has grade $3$ in the empty context.

$$
\mathsf{fresh}_D\bigl(Y,m.\mathsf{first}_P(y,z.\mathsf{next}_{R,y}(z,y',h,z'.E_{y',h}))\bigr).
$$

Since $h:R(y',y)$ is impossible, the family of grade-$0$ bodies $E_{y',h}$ is the function out of the empty domain.
The $\mathsf{next}$ command has grade $1$ with $z:\mathsf{mem}(y,P)$ in scope, and the enclosing $\mathsf{first}$ has grade $2$. Thus the first transition of this example has a concrete successor body.
For the calculation choose admissible witnesses $\delta=([],n=n,\varnothing)$ and $h_0=0$, and use the explicit reservation in [section 11](#cps-11).
The preceding specification gives the conclusions that hold for every classical choice.

### 1. The initial matrix and the installation column

Write $v_t=(t,t,t,t)$. With $d=3$ the initial matrix is $\operatorname{expand}(\operatorname{seed}(5),4)=(v_0,v_1,v_2,v_3,v_4)$.
Here $q=F=3$, the initial fuel chain is $(0,1,2)$ and all labels are zero. With empty history and no free set parameters, our choice $h_0=0$ gives $a=o=1$.
Removing $v_4$ exposes the desired parent immediately. The highest parent of column $3$ is $b=2$ at row $H=3$, so $L=3-2=1$.

### 2. Reservation and installation

The expansion index is $o+4=5$. The copied block consists of $v_2$ alone, and only its first three coordinates increase with the copy number.

$$
\begin{aligned}
B_t&=(2+t,2+t,2+t,2),& A_u&=(v_0,v_1,B_0,B_1,B_2,B_3,B_4,B_5),\\
(p_0,p_1,p_2)&=(3,4,5),& (i,q_u)&=(4,5),\\
A_{w'}&=(v_0,v_1,B_0,B_1,B_2,B_3,B_4),& q_{w'}&=5.
\end{aligned}
$$

Reservation copies the all-zero label map. Installation uses the first address $a_\ast=0$, so $\lambda_{w'}(4)=0$ and the next available address is $1$.
At row $2$ the parent of column $5$ is column $4$, giving the new marker’s reference witness $4\prec^{w'}_2 5$.

### 3. The next instruction

Now $T'(4)=\mathsf{some}(\delta)$, $Y_4=\nu(5)$, $\Gamma'=[m:M^{D}_{Y_4}]$, $\bar\rho'(m)=\mathsf{key}^{4,0}_{0,D}(Y_4)$ and $F'=2$.
The unique answer $\star$ to $\mathsf{fresh}$ takes control to $\mathsf{first}_P(y,z.\mathsf{next}_{R,y}(z,y',h,z'.E_{y',h}))$.
The external number $y$ is requested only by this next instruction. The entire $\mathsf{fresh}$ step above used BM4 indices $0,5,0$, in that order.
For the standard name supply $\nu(k)=\{k\}$ the new name is $Y_4=\{5\}$. The formula $n=n$ holds for every number. The premises for making a membership token in this calculus are the references $m:M^{D}_{Y_4}$ and $v:D(n)$ supplied to $\mathsf{pack}$.

[initialWorld / initialChain](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L29), [start](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledExecution.lean#L77), [atPivot](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicCallReserve.lean#L26), [fork](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFuelAllocation.lean#L83), [fresh](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicStoredExecution.lean#L47), [fullSupply](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptorHeap.lean#L25), [expandRaw / expand](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/BMS/Reference.lean#L249).

<a id="cps-13" name="cps-13"></a>

## 13. From one-step descent to the upper bound for $Z_2$

### 1. From a proof of the minimum principle to a closed command

Let $\varphi(y,x)$ be an arithmetic comparison on the naturals, and let $R(y,x)$ be its standard interpretation. Start with a $Z_2$ Hilbert derivation $D$ of the following sentence.

$$
\operatorname{Min}(\varphi)=\forall X\bigl((\exists x\;x\in X)\to\exists x\,(x\in X\land\forall y\,(\varphi(y,x)\to y\notin X))\bigr).
$$

The translation $\mathtt{prepareRestricted}$ reorganizes set equality and extensionality, preserving this conclusion. Compiling the resulting derivation yields its producer $P_D$.
The consumer uses $\mathsf{first}$ to request an inhabitant at the designated name $P=\nu(0)$. Given a receipt for a proposed minimal element $x$, it can use $\mathsf{next}$ to request a smaller element.
Linking producer and consumer gives a closed command in $\Gamma=[]$. Its cap $V=\mathtt{proofCap}(\varphi,D)$ is fixed before any reply, and its grade is $V+1$.

### 2. Relate receipts to the actual run

Each step preserves valid references, the fuel chains that support saved grades, and the source condition. A funded record of grade $g$ has a length-$g$ chain at row $H$ ending at its column, a type row below $H$, and funded children.
The complete log retains replies even after the environment drops a receipt. If a run starting with an empty environment issues $\mathsf{next}$ at $x$, then $x$ was an actual earlier reply.

### 3. Extending a source descent permits one more machine step

Suppose that all actual replies along a run occur in a finite $R$-descent $s$. Place the newest element first, so that a one-element extension is $y::s$.
Use $\star$ for an internal instruction and $y$ for $\mathsf{first}$. If $\mathsf{next}$ asks for a predecessor of $x$, take the immediate younger neighbor $z$ of an occurrence of $x$ in the extended list. It exists since $x$ was in $s$, and $R(z,x)$.
In every case the compatible run extends by one step to a strictly smaller matrix. An internal instruction can itself account for one source extension.

### 4. Take least reachable matrices to obtain an order embedding

Let $\mathcal A_x$ be the set of matrices reached by actual runs compatible with some finite $R$-descent ending at $x$. Applying step 3 to the singleton $[x]$ gives a member below the initial matrix.
Put $f(x)=\min\mathcal A_x$ in the BM4 well-order. Extending a run attaining this minimum along $R(y,x)$ yields a matrix $B$ satisfying the following inequalities.

$$
f(y)\ \le_{\mathrm{BM4}}\ B\ \mathrel{\triangleleft_{\mathrm{BM4}}^{+}}\ f(x)\ \mathrel{\triangleleft_{\mathrm{BM4}}^{+}}\ \operatorname{seed}(V+3).
$$

Comparability of $R$ makes $f$ an order embedding. Taking the supremum over recursive linear presentations with $Z_2$ proofs of their minimum principles gives $|Z_2|_{\mathrm{WO}}\le\operatorname{ot}(\mathrm{BM4})$.
This comparison uses the BM4 well-order, the full standard model and classical choice in the metatheory. The converse inequality uses a separate proof covering the segment below each finite-height seed.

[prepareRestricted](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/PeirceSetEquality.lean#L58), [minimum](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Compiler.lean#L48), [link](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenChallenger.lean#L209), [nextAuthorized](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicReceiptHistory.lean#L263), [advanceRun](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L66), [rankFromEntry](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L80), [embedPresented](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean#L48), [ordinal comparison](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean#L63), [matrixWellOrder](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/MatrixWellOrder.lean#L12), [equality](https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L46).
