# Goucher’s Upper Bound for Second-Order Arithmetic

From a proof of the least-element principle to a BM4 ranking of the tree of finite descending sequences

This account follows Adam P. Goucher’s [z2_eq_bm4, commit fd800ec][uo-repo].

## 1. An ordinal bound from a single proof

Fix a recursive linear order $R$ on the natural numbers. Let the arithmetical formula $\varphi(y,x)$ express the relation $yRx$, meaning that $y$ precedes $x$. The assertion that every nonempty set has an $R$-least element takes the following form.

$$
M_\varphi=\forall Y\bigl[(\exists a\,a\in Y)\to\exists x\bigl(x\in Y\land\forall y\,(\varphi(y,x)\to y\notin Y)\bigr)\bigr].
$$

Given a finite $Z_2$ proof $D$ of this sentence, what can we say about the order type of $R$? Here $Z_2$ is a classical first-order Hilbert system with separate sorts for numbers and sets and with comprehension for arbitrary second-order formulas.

From $D$ and $\varphi$, Goucher determines a natural number $V$. Let $B$ be the set of generated BM4 matrices, and write $a\prec b$ when one or more strict expansions lead from $b$ to $a$. Write $E_h$ for the initial matrix of height $h$ and $B_{<b}=\{a\in B:a\prec b\}$ for the initial segment below $b$. **Assuming that $(B,\prec)$ is a well-order**, the upper-bound theorem gives the following order embedding.

$$
(\mathbb N,R)\hookrightarrow (B_{<E_{V+3}},\prec).
$$

Taking the supremum of the order types of the recursive linear orders for which $M_\varphi$ has a proof gives $|Z_2|_{\mathrm{WO}}\le\operatorname{ot}(B)$. The number $V$ in the formula tells us more about each individual proof. The matrix $E_{V+3}$ is already fixed before we run the program or choose any numbers as external replies. [Definition of the ordinal][uo-present] · [The embedding theorem for an individual proof][uo-embed]

### Four objects associated with a proof

1. **The producer $P_D$.** From the proof $D$, it builds code that passes evidence for the conclusion to the rest of the computation.
2. **The closed command $c_D$.** We link $P_D$ to a program that, on receiving a candidate for the least element, asks for a smaller one.
3. **The matrix $A(q)$ of an execution state.** This matrix strictly decreases at every step of $c_D$. We also keep track of the numbers supplied as external replies.
4. **The ranking $h(s)$ of descending sequences and the ranking $f(x)$ of elements.** Whenever we extend a descending sequence in $R$ by one term, we can advance the execution to match. Using this fact, we pass from the matrix attached to an execution state to a matrix for a descending sequence $s$, and then to a matrix for an element $x$ itself.

## 2. Assigning producers to Hilbert proofs

### 2.1 What does the translation assign to each node?

Consider a node with formula $A$ in a $Z_2$ proof. The subproof $D$ ending at that node tells us that, given a continuation specifying what to do with evidence for $A$, we can build code that passes the evidence to it. In the proof trees below we write $\vdash_F A\;[P_D]$. Here $F$ lists the sorts of the free variables allowed in $A$, and the annotation in brackets gives the producer we attach to the node. The original Hilbert proof records $\vdash_F A$. [Definition of a Hilbert proof tree][uo-hilbert]

Write $[A]_\eta$ for the type interpreting $A$ under the assignment $\eta$. A continuation of type $K(a)$ takes a value of type $a$ and carries out the remaining computation. To call a value of type $\mathsf{proc}(a,b)$, we pass an argument of type $a$ and a continuation of type $K(b)$ to receive the result. To call a value of universal type, we choose a number or set $u$ and pass a continuation for the evidence at $u$. Goucher takes $\mathbb N$ as the domain of numbers and $\mathcal P(\mathbb N)$ as the domain of sets. [Call arguments for each type][uo-slots]

The producer $P_D$ consists of a natural number $b_D$ and a code-generating function $\mathrm{emit}_D$. The number $b_D$ gives a lower bound on both the row bound $V$ for types and the local grade $d$ of the command. A call can enter a body stored at a different grade, so $d$ alone does not determine the length of a run. The context $\Gamma$ lists the slots the command may refer to and their types. The translation establishes the following property at each node of the proof tree.

$$
V,d\ge b_D,\qquad (k:K([A]_\eta))\in\Gamma \qquad\Longrightarrow\qquad \Gamma\vdash_V^d \mathrm{emit}_D(\eta,k).
$$

Only the command appears on the right. The command uses the reference $k$, and $\eta$ assigns values to the free variables of the formula. Along with the command, Lean’s `emit` supplies evidence that every `fresh` in it has a source formula and an assignment, and that the external requests `first` and `next` do not occur in this code. These requests enter in Section 3, when we link the other program. The display suppresses arguments determined by the context and grades. [Definition of a producer][uo-prod] · [The source condition on commands][uo-source-cert]

The upper-bound proof begins by translating set equality $U=W$ in the input proof $D$ into $\forall n\,(n\in U\leftrightarrow n\in W)$. The tree produced by `prepareRestricted` dispenses with primitive substitution for set equality and the extensionality axiom as leaves. Its conclusion $M_\varphi$ for the arithmetical formula $\varphi$ is unchanged. Once `leaves` supplies a producer for each axiom occurrence in the tree, `compile` recurses on the last inference. It combines two premise producers at modus ponens (MP) and uses one at generalization. The original proof has no additional hypotheses, so the compiler’s list of extra hypothesis slots is empty. [Preprocessing set equality][uo-ext] · [Choosing axiom producers][uo-zcompiler] · [Recursion on the proof tree][uo-compile]

### 2.2 From two axioms to a closed theorem

Let us translate a small proof built from the axioms and inference rules in Lean. Write $E(t)$ for $t+0=t$ and $H$ for $\forall m\,E(m)$, and let $S$ denote the successor symbol. Our goal is $\forall n\,E(Sn)$. The left leaf is the addition axiom $H$ of $Z_2$. The right leaf is the logical axiom specializing $H$ to the term $Sn$. The notation $\vdash_n$ allows the number variable $n$ to occur free, and $\vdash_{\varnothing}$ denotes the empty free-variable context.

$$
\dfrac{\dfrac{\overline{\vdash_n H\;[P_0]}\quad \overline{\vdash_n H\to E(Sn)\;[P_{\mathrm{sp}}]}}{\vdash_n E(Sn)\;[P_1]}\ {\scriptstyle\mathrm{MP}}}{\vdash_{\varnothing}\forall n\,E(Sn)\;[P_2]}\ {\scriptstyle\forall}
$$

The premises of each inference appear above its horizontal line. Once we choose the two leaf producers, we have $P_1=\mathsf{mp}(P_0,P_{\mathrm{sp}})$ and $P_2=\mathsf{generalize}(P_1)$. Universal specialization $H\to E(Sn)$ is **an axiom with no premises**. MP combines it with $H$. The final universal generalization takes one premise in which $n$ is free and binds $n$. [Addition axiom][uo-addzero] · [Universal specialization axiom][uo-spec-ax] · [The two inferences in the compiler][uo-mp]

What does each leaf deliver? The producer $P_0$ passes a value of universal type that can take a natural number $m$ and deliver evidence for $E(m)$. The producer $P_{\mathrm{sp}}$ passes a procedure $f$ that takes two arguments, the universal value $v$ and a reference $k$ for receiving evidence for $E(Sn)$. If $\eta(n)=u$, the body of $f$ is $\mathsf{call}(v,S(u),(k))$. When MP connects the two leaves, the value that $P_0$ supplies becomes the first argument of $f$. [Producer for the arithmetic axiom][uo-arith-leaf] · [Body of the specialization procedure][uo-specialize]

We can compute $b_D$ for this example. An equation has rank $0$, and universal quantification raises the rank of its body by $2$. An implication whose antecedent and consequent have ranks $r,s$ has rank $\max(r,s+1)+1$. Thus $H$ has rank $2$ and $H\to E(Sn)$ has rank $3$. Each of the seven arithmetic axioms has a producer built from the fact that the axiom is true in the standard natural numbers. Choosing this producer for the addition axiom gives $b_0=3\cdot2+2=8$. For specialization we have $b_{\mathrm{sp}}=0+16=16$. MP gives $b_1=8+16+2+3+4=33$, and generalization gives $b_2=33+0+5=38$. [Bound for the arithmetic axioms][uo-arith-limit] · [Formula ranks][uo-slots]

Since the conclusion is a closed sentence, we can take the empty assignment $\varnothing$ and a context containing just $k$. The translation of the tree then gives the command in the following judgment.

$$
k:K([\forall n\,E(Sn)]_{\varnothing})\ \vdash_{38}^{38}\ \mathrm{emit}_{D_2}(\varnothing,k).
$$

Here $D_2$ is the entire tree above. The bound $38$ was calculated for the particular leaf producers we chose. Lean’s general entry point chooses a producer for a theory axiom by applying `Classical.choice` to a proof of existence. [Choice of leaf producer][uo-zcompiler]

### 2.3 Connecting the two premises of MP with two allocations

Return to an arbitrary instance of MP. Suppose $D_a$ proves $A$ and $D_f$ proves $A\to B$. The context $\Gamma$ contains a reference $k:K(b)$ waiting for evidence for $B$. Write $a=[A]_\eta$, $b=[B]_\eta$, and $t=[A\to B]_\eta=\mathsf{proc}(a,b)$. The fresh references for the two premises are $k_a:K(a)$ and $k_f:K(t)$. The two premise producers have construction bounds $b_a,b_f$.

To read the tree, first distinguish the two premises of `alloc`. The command $\mathsf{alloc}_T^e(\vec z,B,h.c)$ captures the slots listed in $\vec z$ and stores the body $B$ at grade $e$. Execution then continues with $c$, where the fresh reference $h:T$ is available. **The left premise gives the body to enter when $h$ is called.** **The right premise gives the command to enter immediately after allocation.** When $T$ is a continuation type, the only call index is $()$, so it suffices to write down the single branch of $B$. [Command constructors][uo-command]

Put $\Delta=(f:t,k:K(b))$, and let $x:a$ be the argument to pass to $f$. The context $x,\Delta$ is obtained by adding the slot for $x$ at the head of $\Delta$. The row bound $V$ is the same throughout the tree, so we abbreviate the judgment using $\vdash^e$. The call rule, which has no premises, gives $c_0$. The derivations for $c_a$ and $c_f$ come from the induction hypotheses for the two subproofs.

$$
c_0=\mathsf{call}(f,(),(x,k)),\qquad c_a=\mathrm{emit}_{D_a}(\eta,k_a),\qquad c_f=\mathrm{emit}_{D_f}(\eta,k_f).
$$

$$
\dfrac{\dfrac{\overline{x,\Delta\vdash^{0} c_0}\ {\scriptstyle\mathsf{call}}\qquad k_a,\Delta\vdash^{b_a}c_a}{\Delta\vdash^{b_a+1}c_1}\ {\scriptstyle\mathsf{alloc}\,k_a}\qquad k_f,\Gamma\vdash^{m}c_f}{\Gamma\vdash^{m+1}c_{\mathrm{MP}}}\ {\scriptstyle\mathsf{alloc}\,k_f}
$$

The inner `alloc` captures $f,k$, and the outer `alloc` captures only $k$. The following two lines spell out the commands at the inner and bottom conclusions of the tree.

$$
\begin{aligned}
c_1 &= \mathsf{alloc}_{K(a)}^{0}\bigl((f,k),c_0,k_a.c_a\bigr),\\
c_{\mathrm{MP}} &= \mathsf{alloc}_{K(t)}^{b_a+1}\bigl((k),c_1,k_f.c_f\bigr).
\end{aligned}
$$

Execution begins at the bottom, installs $k_f$, and enters **$c_f$ on the right**. When $D_f$ passes a function $f$ to $k_f$, the command $c_1$ installs $k_a$ and enters $c_a$. Once $D_a$ passes $x$ to $k_a$, the command $c_0$ calls $f$ with $(x,k)$. Taking both quantities $V,m+1$ to be at least $b_a+b_f+\mathrm{rank}(A)+\mathrm{rank}(A\to B)+4$ satisfies all the grade conditions in the tree. In Section 2.2, $D_f$ is the specialization axiom on the right and $D_a$ is the addition axiom on the left. [Lean’s `mp` and its capture lists][uo-mp]

### 2.4 Who chooses the number in universal generalization?

Let $s$ be the sort of the variable $z$ that was free in the premise $D_0$. Write $P_0'$ for the producer at that premise and $b_*$ for its bound. The conclusion has type $G=[\forall z^s A(z)]_\eta$, and the slot that receives its value is $k:K(G)$. Once some $u\in I_s$ is chosen, write $a_u=[A]_{\eta[z:=u]}$. To run the premise code at this argument we need a fresh reference $k_u:K(a_u)$. The caller supplies $k_u$ when it eventually calls the universal value $g$ at $u$.

$$
\dfrac{\bigl(k_u:K(a_u)\vdash_V^{b_*} c_u\bigr)_{u\in I_s}\qquad \overline{g:G,\Gamma\vdash_V^{m} c_r}\ {\scriptstyle\mathsf{call}}}{\Gamma\vdash_V^{m+1}\mathsf{alloc}_G^{b_*}\bigl([],u\mapsto c_u,g.c_r\bigr)}\ {\scriptstyle\mathsf{alloc}\,g}
$$

On the left, $c_u$ is $\mathrm{emit}_{D_0}(\eta[z:=u],k_u)$. On the right, $c_r$ is $\mathsf{call}(k,(),(g))$. First the command stores a universal value $g$ with no captured slots and passes it to $k$. The body $c_u$ runs only when a later call $\mathsf{call}(g,u,(k_u))$ arrives. The subscript $u\in I_s$ on the left indexes a family of bodies constructed at the metalevel from the same premise $D_0$. For a number variable, $I_s=\mathbb N$. For a set variable, $I_s=\mathcal P(\mathbb N)$. The bound $b_*+\mathrm{rank}(A)+5$ for generalization is the same for every choice of $u$. [Lean’s `generalize`][uo-mp]

Suppose the recipient of the conclusion in Section 2.2 calls $g$ at $u=2$. The reference $k$ used by $P_1$ is now $k_2$, which is waiting for evidence for $E(S2)$. The last call in Section 2.3 becomes $\mathsf{call}(f,(),(v,k_2))$. Unfolding the body of the specialization procedure $f$ gives $\mathsf{call}(v,3,(k_2))$. The index $3$ specifies the number at which to use the universal value $v$, and $k_2$ receives evidence for $3+0=3$. [The specialization call][uo-specialize]

The Hilbert tree has two further rules for free variables. On the left, $\sigma$ substitutes a term in the free-variable context $G$ for each variable in $F$. On the right, $A^\uparrow$ is the formula $A$ read in a context that also allows the fresh variable $z$. The variable $z$ does not occur in $A$.

$$
\dfrac{\vdash_F A\;[P]}{\vdash_G A[\sigma]\;[P_{\mathrm{sub}}]}\qquad\qquad \dfrac{\vdash_{z^s,F} A^\uparrow\;[P]}{\vdash_F A\;[P_{\mathrm{str}}]}.
$$

For **free substitution**, the producer $P_{\mathrm{sub}}$ evaluates the substitution terms under $\eta$ to obtain the assignment $\sigma^*\eta$. It builds code for running $P$ with that assignment and the same $k$. For **free-variable strengthening**, the producer $P_{\mathrm{str}}$ uses `Classical.choice` to choose some $u\in I_s$ and supplies $P$ with $\eta[z:=u]$ and $k$. Since $z$ does not occur in $A$, interpreting $A^\uparrow$ under this assignment gives precisely the type that $k$ expects. Both rules retain the bound of the premise. [Free substitution and strengthening][uo-free]

### 2.5 Inside an induction-axiom leaf

In the Hilbert tree, induction is a theory axiom with no premises. Its producer builds evidence for the following proposition. Given $X$ and the two pieces of evidence for the antecedent, it delivers a universal value for $\forall n\,(n\in X)$. In the actual code it obtains the two pieces of evidence from the CPS encoding of conjunction.

$$
\forall X\Bigl[\bigl(0\in X\land\forall i\,(i\in X\to i+1\in X)\bigr)\to\forall n\,(n\in X)\Bigr].
$$

Suppose this universal value is called at $n=2$. Write $T_i=\mathsf{mem}(i,X)$, and let $U_X=\mathsf{all}_N(i\mapsto\mathsf{proc}(T_i,T_{i+1}))$ be the type of the induction step. The current context is $\Gamma_*=(k_2:K(T_2),v_0:T_0,s_X:U_X)$. Here $v_0$ and $s_X$ are the evidence for the base case and the induction step, and $k_2$ is the reference the caller supplied to receive the result. The program installs $k_1:K(T_1)$ first and $k_0:K(T_0)$ second. In this order $k_1$ can capture $k_2$, and $k_0$ can capture $k_1$.

For $i=0,1$ put $\Delta_i=(v_i:T_i,s_X,k_{i+1}:K(T_{i+1}))$. Let $B_i$ be the body of $k_i$. It calls $s_X$ at $i$, receives a procedure $f_i:\mathsf{proc}(T_i,T_{i+1})$, and continues with $\mathsf{call}(f_i,(),(v_i,k_{i+1}))$. Writing $c_{\mathrm{start}}=\mathsf{call}(k_0,(),(v_0))$, we obtain the following derivation of the command that installs the two bodies.

$$
\dfrac{\Delta_1\vdash_V^1 B_1\qquad \Delta_0\vdash_V^1 B_0\qquad \overline{k_0,k_1,\Gamma_*\vdash_V^1 c_{\mathrm{start}}}\ {\scriptstyle\mathsf{call}}}{\Gamma_*\vdash_V^2\mathsf{allocBatch}^{1}(L_2,c_{\mathrm{start}})}\ {\scriptstyle\mathsf{allocBatch}}
$$

The list $L_2$ specifies, in order, that $k_1$ stores the captures $(s_X,k_2)$ and the body $B_1$, and that $k_0$ stores the captures $(s_X,k_1)$ and the body $B_0$. Even with two bodies, `allocBatch` is a single command of local grade $2$. Once $c_{\mathrm{start}}$ passes $v_0$, the result of the first induction step goes to $k_1$ and that of the next step goes to $k_2$. When $n=0$, the list is empty and the program passes the base-case token directly to the caller’s continuation. [`forward`, `plan`, and `emit`][uo-ind-plan]

For general $n$ we construct $n$ bodies and their capture lists in the same way. Lean’s `plan` performs the recursion on $n$, and `allocBatch` executes the resulting list. The length of the list depends on the request, but the stated bound for the producer of the entire induction axiom is $20$. [The outer universal value and the producer for induction][uo-ind]

### 2.6 Where fresh occurs in a comprehension leaf

Fix an assignment $\eta$ to the parameters of the formula $\theta(z,\vec p)$. We want to build evidence for $\exists Y\,\forall n\,(n\in Y\leftrightarrow\theta(n,\vec p))$. For each number $n$ write $D_n=[\theta(z,\vec p)]_{\eta[z:=n]}$. All these types have the same row $r=\mathrm{rank}(\theta)$ and form a family $D=(D_n)_{n\in\mathbb N}$. For a fresh name $Y$, put $\mu_n=\mathsf{mem}(n,Y)$. The reference $m:\mathsf{marker}(Y,r,D)$ lets us pass between tokens of type $\mu_n$ and values of type $D_n$. [Interpreting the formula as a family of types][uo-ca]

Let $E$ be the type of the whole existential formula, $G_Y$ the type of the universal formula at $Y$, and $I_{Y,n}$ the type of the biconditional inside it. Let $\Gamma$ be a context containing $k:K(E)$. In $\Gamma_m=(m,\Gamma)$ and $\Delta_{Y,n}=(k_n:K(I_{Y,n}),m)$ the type of $m$ is as above. Assuming $V\ge r+20$ and $d\ge20$, we can unfold `fresh` together with the `alloc` that immediately follows it.

$$
\dfrac{\left(\dfrac{\bigl(\Delta_{Y,n}\vdash_V^5 B_{Y,n}\bigr)_{n\in\mathbb N}\qquad g:G_Y,\Gamma_m\vdash_V^{d-2}W_Y(g,k)}{\Gamma_m\vdash_V^{d-1} C_Y}\ {\scriptstyle\mathsf{alloc}\,g}\right)_{Y\in I_S}}{\Gamma\vdash_V^d\mathsf{fresh}_D(Y,m.C_Y)}\ {\scriptstyle\mathsf{fresh}}
$$

The bottom `fresh` requires a body for each name $Y$. The name $Y$ is a parameter in the set domain $I_S$. The new slot in the context is $m$, a reference to the declaration for that name. The body $C_Y$ stores a universal value $g$ whose only capture is $m$.

$$
C_Y=\mathsf{alloc}_{G_Y}^5\bigl((m),n\mapsto B_{Y,n},g.W_Y(g,k)\bigr).
$$

The left premise $B_{Y,n}$ provides the body that will pass evidence for the biconditional to $k_n$ when $g$ is called at $n$. On the right, $W_Y(g,k)$ is the command generated by Lean’s `witness`. It builds an existential witness that captures $g$ and passes that witness to $k$. When this evidence is used, it calls the opponent’s universal value at $Y$ and supplies $g$. [`schema` and `witness`][uo-ca-body]

The body $B_{Y,n}$ uses `alloc` to store one procedure for each of the two implications and combines them using the CPS encoding of conjunction. The bodies entered when those procedures are called show why $m$ is needed. In the first line $z$ is the membership token supplied as an argument. In the second line $z$ is the token freshly bound by `pack`.

$$
\begin{aligned}
z:\mu_n,\ k_\theta:K(D_n),\ m &\vdash_V^0 \mathsf{unpack}_n(m,z,k_\theta),\\
v:D_n,\ k_\mu:K(\mu_n),\ m &\vdash_V^1 \mathsf{pack}_n\bigl(m,v,z.\mathsf{call}(k_\mu,(),(z))\bigr).
\end{aligned}
$$

One direction retrieves the stored value of type $D_n$. The other packages the received value of type $D_n$ and passes on a membership token. Both directions use the same $m$, so the two pieces of evidence refer to the same declaration of $Y$. If the axiom still has parameters $\vec p$, repeated formation of outer universal values as in Section 2.4 closes the axiom. [The two bodies for the biconditional][uo-ca-body] · [Universal closure over the parameters][uo-ca-close]

Return to the proof $D$ from Section 1. Attaching producers to its leaves and proceeding up to the last inference of $D$ gives $\vdash_{\varnothing} M_\varphi\;[P_D]$ at the root. So far the choice of the reference $k$ that receives evidence for $M_\varphi$ has been arbitrary. In the next section we choose a particular program to connect to $k$.

## 3. A program that uses the least-element principle

Take $M_\varphi$ as the conclusion of $D$. The producer from Section 2 is now ready to pass on evidence for the least-element principle. What code should we put in the continuation that receives this evidence? Applying $M_\varphi$ once in a mathematical argument gives us almost the entire body of the continuation. From here on, write $yRx$ for $\varphi(y,x)$ and $M_R$ for $M_\varphi$.

### 3.1 A three-line use of the least-element principle

Suppose someone promises us, “$P$ is nonempty, and for any element of $P$ you give me, I will return a smaller element of $P$.” The proposition proved by $D$ is the following.

$$
M_R\;\equiv\;\forall Y\Bigl[(\exists a\,a\in Y)\to\exists x\bigl(x\in Y\land\forall y\,(yRx\to y\notin Y)\bigr)\Bigr].
$$

1. Ask the other party for an element of $P$. Once we receive $a\in P$, we can apply $M_R$ to $P$. We obtain a candidate $x$ for the least element, together with $p_x:x\in P$ and the evidence of minimality $m_x:\forall y\,(yRx\to y\notin P)$.
2. Give the other party this very $x$ and $p_x$. Keeping the promise means supplying a smaller element $y$ and two pieces of evidence, $e:yRx$ and $p_y:y\in P$.
3. Apply $m_x$ first to $y$ and then to $e$ to obtain $m_x(y)(e):y\notin P$. Applying this last piece of evidence to $p_y$ yields a contradiction.

These three lines also appear in a semantic lemma in Lean. In the last line, `minimal` is $m_x$, and `edge` and `found` are the two pieces of evidence just supplied by the other party. [The three lines in Lean][uo-three]

```lean
obtain ⟨x,member,minimal⟩ := existsMin p inhabited
obtain ⟨y,edge,found⟩ := step x member
exact minimal y edge found
```

In the proof as a whole, these three lines occupy the right premise of the following cut. Here $H_0$ is the first promise, $\exists a\,(a\in P)$, and $H_1$ is the second, $\forall x\,(x\in P\to\exists y\,(yRx\land y\in P))$.

$$
\frac{D:\ \vdash M_R\qquad M_R,H_0,H_1\vdash\bot}{H_0,H_1\vdash\bot}\;\mathrm{cut}
$$

### 3.2 Translating the two promises into commands

The producer $P_D$ from Section 2 is the program for the left premise. Goucher writes the program for the right premise directly. It executes `first` when it uses the first promise and `next` when it uses the second.

| Command | What the program requests | What the external reply supplies |
|---|---|---|
| `first P` | “Give me an element of $P$.” | A reply $a$ and a membership token $p_a:\mathrm{mem}(a,P)$ |
| `next R x pₓ` | “Here is a token for $x\in P$. Give me an element of $P$ smaller than $x$.” | A legal reply $y$, evidence for $yRx$, and a fresh token $p_y:\mathrm{mem}(y,P)$ |

The program for $D$ proposes the candidate $x$ for the least element. The program for the right premise asks for a number smaller than the candidate, and the external respondent chooses which $y$ to supply. We use the external name $\nu(0)$ for $P$. There is no need to construct a set without a least element in advance. The program asks for each promised element when it needs it.

For example, take $R$ to be $<$ on the natural numbers and suppose the candidate is $x=5$. If the reply to `next` is $3$, the program passes $3$ and the evidence for $3<5$ in turn to the minimality procedure, obtaining $3\notin P$. It then supplies the token for $3\in P$ that it just received. If the candidate is $0$, there is no smaller natural number, so that `next` admits no legal reply. For general $R$, the producer for the comparison formula takes the respondent’s $\ell:yRx$ and builds evidence for $[\varphi(y,x)]$ to pass to the minimality procedure. [The two requests and the use of minimality][uo-cons] · [Evidence for the comparison formula][uo-bridge]

Lean’s `link` connects the programs for the two premises. Using `alloc`, it stores a continuation with the instruction “On receiving evidence $v$ for $M_R$, specialize $v$ to $P$ and carry out the argument above.” It passes the reference $k:K([M_R])$ to $\mathrm{emit}_D$. When the code for $D$ calls $k$, the three-line argument begins to run. The encodings of $\exists x\,A(x)$ and $A\land B$ are $\neg\forall x\neg A(x)$ and $\neg(A\to\neg B)$, respectively, so the code passes $x,p_x,m_x$ on in succession through continuations. The linked command $c_D$ is closed and starts with an empty list of slots. Its row bound is $V=\mathrm{proofCap}(\varphi,D)$ and its initial local grade is $d=V+1$. [Definition of `link`][uo-link] · [The closed command][uo-embed]

## 4. How the BM4 matrix decreases during execution

To execute $c_D$, we need to locate the values to which the current command refers. An execution state $q$ therefore contains the current command, the list $\Gamma$ of slot types, an environment $\rho$ associating slots with value records, and a declaration table $T$ for set names. A value record stores the body to call, the values to which that body refers, a column number in the BM4 matrix, and a logical address. For a set introduced by comprehension, $T$ retains the source formula and the assignment to its parameters. The formula may contain set quantifiers. [The declaration table and renaming][uo-table] · [Execution states][uo-step]

### Matrix expansions for a single command

The state $q$ also carries a BM4 matrix $A(q)$ and its active column. For a value to be accessible during execution, the column containing it must be an ancestor of the active column at the relevant row. The row of its type must be at most $V$. Entering a stored body also requires a chain of ancestors appropriate to its local grade. The execution rule for each command expands the matrix as far as necessary to preserve these conditions in the next state.

- **`call`** expands the matrix until it reaches the column containing the value to be called. Once that column is exposed as the pivot at the relevant row, execution enters the stored body. The well-foundedness of BM4 is used here as well, to show that finitely many expansions suffice to reach this column.
- **`alloc`, `allocBatch`, `fresh`, and `pack`** expand the matrix to make room for a new record. A single `allocBatch` can provide places for finitely many records.
- **`unpack`** uses a marker at row $r+2$ when the type interpreting $\theta$ has row $r$. It exposes the marker’s column as the pivot, copies the necessary block, and passes the value inside the token to the continuation. Renaming the copied set names together with the names in their declarations preserves the type of the value.
- **`first` and `next`** prepare a place for the reply token in advance. Every legal reply gives the same matrix in the next state.

Executing one command can take several BM4 expansions. Let $\mathrm{Ans}(q)$ be the set of replies allowed at state $q$, and let $q[a]$ be the successor state for reply $a$. In a state satisfying the conditions above, the next matrix $A'$ is determined before the reply is chosen.

$$
\forall q\;\exists A'\prec A(q)\;\forall a\in\mathrm{Ans}(q)\quad A(q[a])=A'.
$$

Already at the initial state $q_0$ we have $A(q_0)\prec E_{V+3}$, since execution starts at the matrix obtained by expanding $E_{V+3}$ once at index $V+2$. Thus an infinite legal run would yield an infinite descent in BM4. [Expansions to the pivot][uo-route] · [One execution step][uo-step] · [The initial state][uo-initial] · [The bound on the initial matrix][uo-start]

To determine how far we can descend in $R$, we must also remember the external replies. To ask for a number smaller than $z$, `next` needs a token for $z\in P$. Execution began with an empty environment, and $P$ is distinct from the names issued by `fresh`. Tracing the token back to its source therefore identifies **an earlier `first` or `next` to which the reply was $z$**. Even if the current environment $\rho$ no longer contains that reply, the execution history still records it. [The token-origin lemma `nextAuthorized`][uo-origin]

## 5. From descending matrices to a bound on the order type

The matrix $A(q_0)$ from Section 4 bounds the matrices encountered during execution. What more do we need to bound the order type of $R$ by this matrix? A similar question arises in the ordinal analysis of Peano arithmetic.

Suppose Peano arithmetic with a free predicate $X$ proves transfinite induction along $R$. This principle gives $\forall x\,(x\in X)$ from the assumption that, for every $x$, if all its predecessors belong to $X$, then $x$ belongs to $X$ as well. Applying the least-element principle of Section 3 to the complement of $X$ gives the same conclusion. Embedding the finite proof into a system with the $\omega$-rule and eliminating cuts gives a derivation of height $\alpha<\varepsilon_0$. What $\alpha$ measures here is **the height of the derivation**.

This is where the **boundedness theorem** enters. In Pohlers’ formulation, induction on the height of the derivation shows that $\forall x\,(x\in X)$ remains true when the predicate $X$ in the conclusion is interpreted as the set of elements of $R$ of rank less than $2^\alpha$. Since every element belongs to this initial segment, $\operatorname{ot}(R)\le 2^\alpha<\varepsilon_0$. Taking the supremum of the order types of all such $R$ gives $|\mathrm{PA}|_{\mathrm{WO}}\le\varepsilon_0$. [Pohlers, Introduction to ordinal analysis, slides 30, 49, 71–74][uo-pohlers]

Goucher shows that each step down in $R$ can be matched by an execution step. Even at the same element $x$, the matrix can vary with the earlier replies and the current continuation. Let us therefore fix a finite descending sequence and answer the program’s requests using only numbers from that sequence.

### Extending a descending sequence by one term

Let $T_R$ be the tree consisting of the empty sequence and all finite sequences satisfying $x_{i+1}Rx_i$. For $s\in T_R$, call a run *compatible* with $s$ if every number supplied as a reply so far occurs in the sequence. The order and multiplicity of the replies may differ from those in the sequence. Let $C(s)$ be the set of final matrices of all such finite runs. The empty run is compatible with every $s$, so $A(q_0)\in C(s)$.

Suppose that appending $y$ to $s$ gives a sequence $s^\frown y$ that also belongs to $T_R$. Starting from **any run** compatible with $s$, we can take one more step according to the next command.

- For `first`, reply with the newly appended $y$.
- If `next` asks for a number smaller than $z$, the token lemma of Section 4 says that $z$ was a previous reply and hence belongs to $s$. Reply with the term immediately following that occurrence of $z$ in the extended sequence. For example, after appending $1$ to $(7,5,3)$, answer `next(3)` with $1$ and `next(7)` with $5$. We need the whole descending sequence because a request may revisit an earlier reply.
- For an internal command, take one step without an external reply.

In all three cases the new run is compatible with $s^\frown y$ and the matrix decreases. Only adjacent terms were compared, so this step does not require transitivity of $R$. [`neighbor` and `advanceRun`][uo-advance]

$$
\forall A\in C(s)\;\exists A'\in C(s^\frown y)\;(A'\prec A).
$$

### Ranking descending sequences and obtaining an order embedding

Here we use the fact that we could choose **any** compatible run. Before we know which $y$ will be appended next, fix a matrix for $s$. Since BM4 is a well-order, we can take $h(s)=\min_\prec C(s)$. The extension lemma applies in particular to a run attaining this minimum. If $A'$ is the next matrix, then $A'\in C(s^\frown y)$. Writing $\preceq$ for $\prec$ with equality adjoined, we obtain

$$
h(s^\frown y)\ \preceq\ A'\ \prec\ h(s).
$$

Thus $h$ strictly decreases along each branch of $T_R$, and $T_R$ is well-founded. Write $\|A\|=\operatorname{ot}(B_{<A})$ for the rank of a matrix $A$ in BM4. Induction on the tree shows that the rank of each node $s$ is at most $\|h(s)\|$. With leaves assigned rank $0$, the rank of a sequence ending in $x$ is the order type of the initial segment of $R$ below $x$. The rank of the empty sequence is the order type of the whole of $R$. At the root we obtain the desired inequality.

$$
\operatorname{ot}(R)=\operatorname{rk}_{T_R}(\varnothing)\ \le\ \|h(\varnothing)\|\ \le\ \|A(q_0)\|\ <\ \|E_{V+3}\|.
$$

In the example of Peano arithmetic, $2^\alpha$ bounded the order type using a single derivation. Here $\|E_{V+3}\|$ plays that role. The bound follows because, from the initial state determined by $D$ and $\varphi$, we can answer requests along every descending sequence in $R$ and along each of its extensions.

In Lean the same minimization is applied directly to each element $x$. The predicate `atTip` says that a run compatible with some descending sequence ending in $x$ has reached the given matrix. The function `rankFromEntry` takes $f(x)$ to be the least matrix satisfying this condition. Equivalently, we take the minimum of $h(s)$ over all $s$ ending in $x$. If $yRx$, extending a run attaining $f(x)$ by one step gives $f(y)\preceq A'\prec f(x)$. Thus $f$ strictly preserves order. Since $R$ is linear, the map is injective and reflects order. This is the order embedding of Section 1. [`rankFromEntry` and `embedClosed`][uo-rank]

### Combining the upper and lower bounds

In the other direction, fix a height $h$ and construct a recursive linear order into which the initial segment $B_{<E_h}$ embeds. Finite certificates verifying expansions, together with a reflection argument inside the model, show that the least-element principle for this order holds in every model of $Z_2$, including nonstandard models. First-order completeness gives a Hilbert proof of the principle. As $h$ increases, these initial segments are cofinal in BM4. Combining this with the upper bound gives equality. The companion note considers how far one can weaken the metatheory needed for the upper bound. [The Hilbert proof at fixed height][uo-lower] · [Well-ordering of BM4][uo-wo] · [Combining the two inequalities][uo-eq]

[uo-repo]: https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0
[uo-present]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean#L16-L75
[uo-embed]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean#L16-L55
[uo-prod]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L18-L31
[uo-mp]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L49-L102
[uo-ind]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenInduction.lean#L55-L145
[uo-ca]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicComprehensionLeaf.lean#L122-L150
[uo-ext]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/PeirceSetEquality.lean#L43-L66
[uo-three]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/CounterexampleSource.lean#L62-L65
[uo-bridge]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenChallenger.lean#L82-L91
[uo-cons]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenChallenger.lean#L119-L202
[uo-link]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenChallenger.lean#L207-L217
[uo-table]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L19-L54
[uo-step]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L26-L87
[uo-route]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L58-L96
[uo-initial]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledDispatch.lean#L27-L41
[uo-start]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicFueledExecution.lean#L77-L87
[uo-origin]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicReceiptHistory.lean#L263-L273
[uo-advance]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L23-L75
[uo-rank]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L77-L154
[uo-lower]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/FixedHeightDerivation.lean#L7-L11
[uo-wo]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Converse/MatrixWellOrder.lean#L12-L28
[uo-eq]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Equality.lean#L15-L48
[uo-pohlers]: https://www.uni-goettingen.de/de/document/download/076c91b4fdb3ba17662c7999d7ad3233.pdf/pohlers_slides.pdf#page=62
[uo-hilbert]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/Logic/FirstOrder/Derivation/Core.lean#L157-L185
[uo-slots]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicQuantified.lean#L51-L100
[uo-source-cert]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceTree.lean#L42-L51
[uo-zcompiler]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Compiler.lean#L17-L52
[uo-compile]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L119-L137
[uo-addzero]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean#L55-L83
[uo-spec-ax]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/Foundation/Logic/FirstOrder/Derivation/Core.lean#L92-L97
[uo-arith-leaf]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenLeaves.lean#L79-L96
[uo-specialize]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLogical.lean#L44-L64
[uo-arith-limit]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicArithmeticLeaves.lean#L29-L35
[uo-command]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptor.lean#L53-L66
[uo-free]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L97-L110
[uo-ind-plan]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenInduction.lean#L55-L99
[uo-ca-body]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicComprehensionLeaf.lean#L43-L114
[uo-ca-close]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicComprehensionLeaf.lean#L151-L177
