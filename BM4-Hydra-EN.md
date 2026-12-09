# From Hydras to Bashicu Matrices

Cutting the rightmost leaf in the Kirby–Paris game gives an expansion rule for a single row of numbers.
A second parent relation lets us ask two questions about the same tree.
Which node is the head’s immediate parent?
How far up the tree must we go to find the whole part that will be copied?
Examples in which the answers differ lead to the definition of **BM4**, the fourth version of the Bashicu Matrix System (BMS).

## 1. The Kirby–Paris hydra game

A hydra is a finite tree with root $\rho$.
A head is any leaf other than the root.
On move $n$ ($n=1,2,\cdots$), Hercules chooses a head $H$.
Let $P$ be its parent.

- **If $P=\rho$,** remove $H$ and its edge.
- **If $P\ne\rho$,** remove $H$ and its edge, then attach $n$ copies of the **entire remaining subtree rooted at $P$** to the parent of $P$. The original $P$ stays in place, giving $n+1$ identical subtrees there.

In Figure 1, Hercules cuts $H$ on move 2.
The surviving child $U$ of $P$ appears in both new copies.

~~~mermaid
flowchart TB
  subgraph L["Before the cut"]
    direction TB
    r((ρ)) --- p((P))
    p --- u((U))
    p --- h((H))
  end
  subgraph R["After move 2"]
    direction TB
    s((ρ)) --- q((P))
    s --- q1((P′))
    s --- q2((P″))
    q --- v((U))
    q1 --- v1((U′))
    q2 --- v2((U″))
  end
~~~

**Figure 1.** The roots $P'$ and $P''$ of the copies are siblings of $P$. The game ends when only $\rho$ remains and there is no head left to cut.

**Why the game ends.** Assign $0$ to each leaf. At each parent, sort its children’s values as $\alpha_1\ge\cdots\ge\alpha_k$ and assign the parent $\omega^{\alpha_1}+\cdots+\omega^{\alpha_k}$.
The value at the root is below $\varepsilon_0$.
When the loss of a head lowers the value of $P$ from $\gamma+1$ to $\gamma$, one term $\omega^{\gamma+1}$ at the grandparent becomes a finite sum of copies of $\omega^\gamma$.
The value at the grandparent therefore decreases, as do the values at all its ancestors up to the root.
In Figure 1, $\omega^2$ becomes $\omega\cdot3$.
Kirby and Paris prove in Theorem 2 that every strategy wins and that the arithmetical statement “every recursive strategy wins” is unprovable in Peano arithmetic (PA). [Kirby–Paris, Theorem 2][kp]

<!-- page -->

## 2. Encoding a hydra as a sequence of natural numbers

Each child of the root is the root of a subtree.
Temporarily remove $\rho$ to obtain the forest of these subtrees.
Order the children of each node from left to right and traverse the forest in **preorder**.
Visit a node first, then its children’s subtrees from left to right.
Give each root of the forest depth $0$, its children depth $1$, and so on.
The sequence records these depths in the order visited.
The empty sequence represents the hydra consisting of $\rho$ alone.

| State in Figure 1 | Preorder with $\rho$ omitted | Depth sequence |
|---|---|---|
| Before the cut | $P,U,H$ | $(0,1,1)$ |
| After move 2 | $P,U,P',U',P'',U''$ | $(0,1,0,1,0,1)$ |

**Recovering the tree from the sequence.** A nonempty sequence $(d_0,\cdots,d_{w-1})$ of natural numbers is the depth sequence of an ordered forest if and only if $d_0=0$ and $d_{i+1}\le d_i+1$ for every pair of consecutive entries.
When $d_i=0$, start a new root.
When $d_i>0$, find the nearest node to the left at depth $d_i-1$ and attach $i$ as its last child.
A preorder traversal can descend only one level at a time, but it can climb several levels after finishing a branch.

~~~mermaid
flowchart TB
  r(("ρ")) --- p(("0 · P"))
  r --- q(("4 · Q"))
  p --- u(("1 · U"))
  p --- h(("3 · H"))
  u --- v(("2 · V"))
~~~

**Figure 2.** The number before each node name is its preorder index. The depth sequence is $(0,1,2,1,0)$. Node 2, $V$, immediately precedes node 3, $H$. The parent of $H$ is node 0, $P$, at depth $0$. Node 4, $Q$, attaches directly to $\rho$.

**From the game to a rule for sequences.** In the original game Hercules may choose any head.
Now fix the left-to-right order and **always cut the rightmost head**.
The head is then the last entry of the sequence.
Removing the head from its parent’s subtree leaves a contiguous block immediately preceding that entry.
Cutting and regrowing the hydra can therefore be expressed by deleting the last entry and repeating a final block.
In the original game $n$ was the move number. In the expansions $A[n]$ below, we choose $n\ge0$ independently at each step. [Kirby–Paris][kp] · [Hunter, Definition 1.1][bm]

<!-- page -->

## 3. One-row BMS and the Primitive Sequence System

In the **Primitive Sequence System (PrSS)**, take a depth sequence $A=(d_0,\cdots,d_H)$ and cut its last entry.
If $d_H=0$, just delete that entry.
If $d_H>0$, take the rightmost position $b<H$ with $d_b<d_H$.
This $b$ is the parent of the head.
Let $G$ be the sequence before $b$, and let $B=(d_b,\cdots,d_{H-1})$ run from the parent through the entry just before the head.
Juxtaposition denotes concatenation, so $B^{n+1}$ consists of $n+1$ consecutive copies of $B$.

$$
A=G\,B\,(d_H)\qquad\Rightarrow\qquad A[n]=G\,B^{n+1}.
$$

In Figure 1, $A=(0,1,1)$, $b=0$, and $B=(0,1)$.
Thus $A[0]=(0,1)$, $A[1]=(0,1,0,1)$, and $A[2]=(0,1,0,1,0,1)$.
The other leaf survives the cut as the last $1$ in the block. [Hunter, Definition 1.1 and Introduction][bm]

**Exercise 1. Counting the original and the copies.** In koteitan’s yaBMS, enter `(0)(1)(2)[2]` in `data` and press `expand` once.
Each pair of parentheses encloses one column, and `[2]` specifies how many new copies to append.
The parent of the head $(2)$ is $(1)$, and that column alone forms the block to be copied.
The result is $(0)(1)(1)(1)$, with the original $(1)$ and two copies. [yaBMS calculator][yabms]

### Which trees are in standard form?

Associate an ordinal term with each node $v$ of the forest.
If its children, from left to right, are $v_1,\cdots,v_k$, put $t(v)=\omega^{t(v_1)+\cdots+t(v_k)}$. For a leaf, put $t(v)=1$.
The expression for the forest is the sum of its root terms from left to right.
Section 1 assigned the value $0$ to a leaf. Here $t(v)$ is **the term that $v$ contributes to its parent’s sum**.
When the tree is sorted as in Section 1, we have exactly $t(v)=\omega^{\text{value of }v\text{ in Section 1}}$.

**The standard-form condition for PrSS.** At every node, the terms of its children must be nonincreasing from left to right. The root terms of the forest must also be nonincreasing.
This requires Cantor normal form recursively inside every exponent.
Conversely, given a Cantor normal form below $\varepsilon_0$, turn each term $\omega^\alpha$ into a root and the terms of $\alpha$ into its children. This recovers the standard forest.
Including the empty forest, the standard PrSS sequences have order type $\varepsilon_0$. [Hunter, Introduction][bm]

| Sequence | Expression read from the roots | Standard form? |
|---|---|---|
| $(0,1,1)$ | $\omega^{1+1}=\omega^2$ | Yes |
| $(0,1,0)$ | $\omega+1$ | Yes |
| $(0,0,1)$ | $1+\omega$ | No. The root term on the right is larger. |

The last sequence also satisfies the conditions in Section 2, so it too can be drawn as a forest.
Already for one row, **representing an ordered forest** and **giving a standard BMS notation** are distinct conditions.
Section 5 gives the definition of standardness for BMS in general.

<!-- page -->

## 4. A second parent relation in PSS

A column in the **Pair Sequence System (PSS)** has the form $c_i=(d_i,\ell_i)$.
Draw the ordered forest from the first coordinates and label each node with its second coordinate $\ell_i$.
Then $p_0(i)$ is its parent in this forest.
**To find $p_1(i)$, start at $p_0(i)$, follow the chain of $0$-parents upward, and take the first ancestor $j$ with $\ell_j<\ell_i$.**
If no such ancestor exists, $p_1(i)$ is undefined.
An ancestor with the same label is skipped. [Hunter, Definition 1.1][bm]

Consider $A=(0,0)(1,1)(2,1)$.
The ordinary parent $P=(1,1)$ of the last column $H$ has the same label as $H$.
One more step up leads to $R=(0,0)$.
Thus $p_0(H)=P$ and $p_1(H)=R$.

~~~mermaid
flowchart TB
  subgraph s0["0-parent"]
    direction BT
    v0n0(("R"))
    v0n1(("P"))
    v0n2(("H"))
    v0n1 --> v0n0
    v0n2 --> v0n1
  end
  subgraph s1["1-parent"]
    direction BT
    v1n0(("R"))
    v1n1(("P"))
    v1n2(("H"))
    v1n1 --> v1n0
    v1n2 --> v1n0
  end
  s0 ~~~ s1
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n2,v1n2 cut
~~~

**Figure 3.** Two parent relations on the same three nodes. From this figure onward, an arrow from $x$ to $y$ means that $y$ is the immediate parent of $x$ in the indicated relation. The $0$-parent of $H$ is $P$, and its $1$-parent is $R$.

**How $A[1]$ grows.** Since the head has a $1$-parent, choose the block $(0,0)(1,1)$ starting at $b=R$.
Keep the original and append one copy.
To place the root of the new block at depth $2$, where $H$ was cut, **add $2$ to every depth in the block and keep each label**.

$$
A[1]=\underbrace{(0,0)(1,1)}_{\text{original}}\ \underbrace{(2,0)(3,1)}_{\text{copy}}.
$$

Within the new block, $(3,1)$ is again a child of its own block’s root, $(2,0)$.
The ordinary parent of $(2,0)$ is $P=(1,1)$, the old parent of $H$.
Writing $R',P'$ for the two new nodes, the immediate parent edges after expansion are $R\xleftarrow{0,1}P\xleftarrow{0}R'\xleftarrow{0,1}P'$.
If we change the head to $(2,0)$ in the input $(0,0)(1,1)(2,0)$, it has no $1$-parent.
The block then starts at the ordinary parent $P$, and $[1]$ gives $(0,0)(1,1)(1,1)$ with two **siblings**.

**Exercise 2. Choosing the block to copy.** In `(0,0)(1,1)(2,2)(3,2)[2]`, the $0$-parent of the head is $(2,2)$.
The second coordinates agree, so the $1$-parent is $(1,1)$, one step higher.
Each successive copy of the block $(1,1)(2,2)$ adds a further $3-1=2$ to its first row. [Fish’s BM4 calculator][fish]

$$
A[2]=(0,0)\mid(1,1)(2,2)\mid(3,1)(4,2)\mid(5,1)(6,2).
$$

**The labels also constrain standardness.** The first branch, with labels $0,1,1$, is standard.
The three-row starting matrix gives $(0,0)(1,1)(2,2)$ under $[2]$, and applying $[1]$ to this matrix gives the branch in question.
The same branch with labels $0,0,1$, namely $(0,0)(1,0)(2,1)$, is nonstandard.
If it were standard, it would be reachable by expansion from the lexicographically larger $(0,0)(1,1)$.
After one expansion of that matrix, the second row is all zeros and stays so in every subsequent expansion.
The standard PSS sequences are order-isomorphic to the terms below $D_0D_\omega 0$ in Buchholz’s notation system. [Hunter, Corollary 2.4][bm] · [P進大好きbot’s proof][pss] · [Naruyoko’s correspondence theorem][trans]

<!-- page -->

## 5. BMS with an arbitrary finite number of rows

Write an array of height $h$ and width $w$ as $A=(c_0,\cdots,c_{w-1})$, where $c_i=(a_{0,i},\cdots,a_{h-1,i})$.
**Each column is a node**, and row $r$ defines the $r$-parent relation on those nodes.
Both row and column indices start at $0$.
Write $j\prec_r i$ if following $p_r$ one or more times from $i$ leads to $j$.

1. The $0$-parent $p_0(i)$ is the largest $j<i$ such that $a_{0,j}<a_{0,i}$.
2. For $r>0$, the $r$-parent $p_r(i)$ is the largest $j$ such that $j\prec_{r-1} i$ and $a_{r,j}<a_{r,i}$.
3. If there is no candidate, the parent is undefined. An ancestor at one level is also an ancestor at the preceding level. Thus $j\prec_r i$ implies $j\prec_{r-1} i$ for $r>0$. [Hunter, Definition 1.1][bm]

For example, take $c_0=(0,0,0)$, $c_1=(1,1,1)$, $c_2=(2,2,1)$, and $H=c_3=(3,2,1)$.
This head has three parents, and **all three are distinct nodes**.

| Relation at $H$ | Candidates checked, nearest first | Parent |
|---|---|---|
| $0$-parent | Among the columns to the left, $c_2$ already gives $2<3$. | $c_2$ |
| $1$-parent | The $0$-ancestors $c_2,c_1,c_0$ have second coordinates $2,1,0$. | $c_1$ |
| $2$-parent | The $1$-ancestors $c_1,c_0$ have third coordinates $1,0$. | $c_0$ |

### Standard matrices and their order

Let $\mathbf{k}_h$ be the column of length $h$ with every entry equal to $k$, and put $S_h=(\mathbf{0}_h)(\mathbf{1}_h)$.
The **standard BM4 matrices** form the smallest set containing all $S_h$ and closed under the expansions $A\mapsto A[n]$.
Each standard matrix therefore has a finite expansion history beginning at some starting matrix.
“2-BMS” denotes the part of height at most two. The 4 in “BM4” is the version number.
Trailing rows of zeros at the bottom may be omitted, with the number of columns preserved. [Hunter, Definition 1.1][bm]

To obtain the whole $h$-row part, one can start from diagonal branches $(\mathbf{0}_h)(\mathbf{1}_h)\cdots(\mathbf{m}_h)$ of arbitrary length.
Such a branch is $S_{h+1}[m]$.
For example, the standard one-row sequence $(0,1,2,3)$ is $S_2[3]$.
Starting from $S_1=(0,1)$ alone never produces this sequence. [Hunter, Definition 1.1][bm] · [Definition for a fixed number of rows][porbms]

On standard matrices, the order generated by $A[n]\le A$ agrees with **lexicographic comparison of columns from left to right, comparing entries within each column from row $0$ downward**.
A proper prefix is smaller than its extension.
Since $A[0]$ deletes the last column, every prefix of a standard matrix is standard.
Moreover, $S_{h+1}[1]=S_h$, and every standard matrix lies at or below some $S_h$.
Thus $(S_h)_{h<\omega}$ is cofinal in BM4. [Hunter, Lemma 2.3 and Corollary 2.4][bm]

<!-- page -->

## 6. The BM4 expansion rule

**Step 1. Locate the block to copy in the original matrix.** Fix an expansion parameter $n\ge0$.
Let $A$ have height $h$ and $w>0$ columns. Its head is the rightmost column $c_H$, where $H=w-1$.
If the head has no parent in any row, simply delete $c_H$.
Otherwise, let $t$ be the largest $r$ for which $p_r(H)$ is defined, and let $b=p_t(H)$ be the column index of that parent.
In the matrix below, $R=c_b$ is **the first column to copy**, and $c_H$ is **the column to cut**.

$$
A=\left[ \underbrace{\begin{matrix}a_{0,0}&\cdots&a_{0,b-1}\\ \vdots&&\vdots\\ a_{h-1,0}&\cdots&a_{h-1,b-1}\end{matrix}}_{G} \;\middle|\; \underbrace{\begin{matrix}u_0&x_{0,1}&\cdots&x_{0,q}\\ \vdots&\vdots&&\vdots\\ u_{h-1}&x_{h-1,1}&\cdots&x_{h-1,q}\end{matrix}}_{B_0=(R,\,X_1,\,\cdots,\,X_q)} \;\middle|\; \underbrace{\begin{matrix}v_0\\ \vdots\\ v_{h-1}\end{matrix}}_{c_H} \right].
$$

The prefix $G$ on the left contains the columns before $R$.
The middle block $B_0$ contains **every column** from $R$ up to, but excluding, the head.
Write $X_j=c_{b+j}$ for the successive columns after $R$, with $q=H-b-1$.
If $R$ is the first column, $G$ is empty. If the head immediately follows $R$, then $B_0$ consists of $R$ alone.
In row $r$, the entries of $R$, $X_j$, and the head are $u_r$, $x_{r,j}$, and $v_r$, respectively.

**Step 2. Determine the increment in each cell.** Read across a row $r<t$, above the cut row $t$.
To find **how much** to add in this row, subtract the entry $u_r$ of the starting column from the head entry $v_r$.
The difference is $\Delta_r=v_r-u_r$.
Since $R$ is an $r$-ancestor of the head, $\Delta_r>0$.

Now determine **which cells** in that row receive $\Delta_r$.
The cell in $R$ always does.
The cell in $X_j$ receives the increment exactly when following the $r$-parents of $X_j$ in the original matrix leads to $R$.
Set $e_{r,j}=1$ if it does, and $e_{r,j}=0$ otherwise.
In the notation of Section 5, $e_{r,j}=1$ exactly when $b\prec_r b+j$.
The matrix $D$ records the increments for one copy of $B_0$.
Its first and last data lines stand for every row in the indicated ranges.

$$
\begin{array}{c|cccc} D & R & X_1 & \cdots & X_q\\ \hline 0\le r<t & \Delta_r & e_{r,1}\Delta_r & \cdots & e_{r,q}\Delta_r\\ \hline r=t & 0 & 0 & \cdots & 0\\ t<r<h & 0 & 0 & \cdots & 0 \end{array}
$$

Thus the cut row $t$ and all rows below it are zero in $D$.
Above it, even two cells in the same row can receive different increments, depending on their $r$-parent chains. [Hunter, Definition 1.1][bm] · [BM4 implementation][code]

<!-- page -->

### The first copy and the copies that follow

**Step 3. Cut the head and append the copies on the right.** Write $g_r=(a_{r,0},\cdots,a_{r,b-1})$ for the whole of row $r$ in the prefix $G$.
Appending one copy gives the matrix $A[1]$ below. Its three lines represent each row $r<t$, the cut row $t$, and each row $s>t$, in that order.
Omit a line if its range is empty.
The two vertical rules separate $G$, the original block $B_0$, and the first copy $B_1$.

$$
A[1]=\left[ \begin{array}{c|cccc|cccc} g_r&u_r&x_{r,1}&\cdots&x_{r,q}&v_r&x_{r,1}+e_{r,1}\Delta_r&\cdots&x_{r,q}+e_{r,q}\Delta_r\\ \hline g_t&u_t&x_{t,1}&\cdots&x_{t,q}&u_t&x_{t,1}&\cdots&x_{t,q}\\ g_s&u_s&x_{s,1}&\cdots&x_{s,q}&u_s&x_{s,1}&\cdots&x_{s,q} \end{array}\right].
$$

**The column in the old head’s position.** Immediately to the right of the second vertical rule is $R^{(1)}$, the first copy of $R$.
For $r<t$, its entry is $u_r+\Delta_r=v_r$. For $r\ge t$, the copied value is $u_r$.
Thus $R^{(1)}=(v_0,\cdots,v_{t-1},u_t,\cdots,u_{h-1})^{\mathsf T}$.
The $r$-parent depends on the entries in rows $0$ through $r$ of that column and on the columns to its left.
For $r<t$, these data agree with those of the old head, so $R^{(1)}$ has the same $r$-parent as the old head.
A cell with $e_{r,j}=0$ is also copied. Its value stays $x_{r,j}$.

**Reading the $k$th copy.** Let $1\le k\le n$.
The original matrix determines the indicators $e_{r,j}$ and the increments $\Delta_r$ once for all copies.
The entries at the same positions in the $k$th copy are as follows.

$$
B_k=B_0+kD=\left[ \begin{array}{cccc} u_r+k\Delta_r&x_{r,1}+k e_{r,1}\Delta_r&\cdots&x_{r,q}+k e_{r,q}\Delta_r\\ \hline u_t&x_{t,1}&\cdots&x_{t,q}\\ u_s&x_{s,1}&\cdots&x_{s,q} \end{array}\right].
$$

With two copies, cut the head once and put $B_1=B_0+D$ and then $B_2=B_0+2D$ in its place.
In general, concatenate the blocks in this order.

$$
A[n]=\bigl[\,G\mid B_0\mid B_1\mid\cdots\mid B_n\,\bigr]\quad(n\ge1).
$$

**Boundary cases.** When $n=0$, deleting the head leaves $G\,B_0$.
When $t=0$, we have $D=0$, so $n$ identical copies follow $B_0$.
In the two-row PSS case with $t=1$, the whole block starting at $R$ belongs to its $0$-parent subtree, so the entire first row of the block shifts.
For the empty matrix, $\varnothing[n]=\varnothing$.
After expansion, omit consecutive all-zero rows from the bottom while retaining the number of columns.

**Lexicographic decrease.** If $n>0$ and $t$ exists, row $t$ is exactly where the head and $R^{(1)}$ first differ.
Indeed, $b=p_t(H)$ gives $u_t<v_t$, and all previous rows agree.
Hence $A[n]$ is lexicographically smaller than $A$.
Section 7 explains why this order on standard matrices is a well-order. [Hunter, Lemma 2.1 and Theorem 2.7][bm]

In Exercise 3, $(R,X_1,X_2,X_3)=(a,b,c,d)$.
The middle row has indicators $(1,1,0,0)$, so the first copy adds $1$ to the middle entries of $a,b$ and the second adds $2$ in the same places.

<!-- page -->

### A calculation with three rows

In Fish’s calculator, enter the matrix followed by `[n]` in `Initial variable`.
Choose `Version 4` and `(1) Constant`, enable `Detailed output`, and press `Go` to see the block `B` and the row increments `Delta`. [Fish’s BM4 calculator][fish]

In the following standard matrix, $R,U,V,H$ denote columns $0,1,2,3$, respectively.
The nodes $H$ and $U$ are distinct even though their entries agree.

$$
A=\underbrace{(0,0,0)}_R\ \underbrace{(1,1,1)}_U\ \underbrace{(2,0,0)}_V\ \underbrace{(1,1,1)}_H.
$$

~~~mermaid
flowchart TB
  subgraph s0["0-parent"]
    direction BT
    v0n0(("R"))
    v0n1(("U"))
    v0n2(("V"))
    v0n3(("H"))
    v0n1 --> v0n0
    v0n2 --> v0n1
    v0n3 --> v0n0
  end
  subgraph s1["1-parent"]
    direction BT
    v1n0(("R"))
    v1n1(("U"))
    v1n2(("V"))
    v1n3(("H"))
    v1n1 --> v1n0
    v1n3 --> v1n0
  end
  subgraph s2["2-parent"]
    direction BT
    v2n0(("R"))
    v2n1(("U"))
    v2n2(("V"))
    v2n3(("H"))
    v2n1 --> v2n0
    v2n3 --> v2n0
  end
  s0 ~~~ s1 ~~~ s2
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n3,v1n3,v2n3 cut
~~~

**Figure 4.** The $0$-, $1$-, and $2$-parent relations are drawn separately on the same four nodes. An isolated node is a root in that row. The entry of $V$ in row $1$ is $0$, so it has no $1$-parent. It is a $0$-descendant of $R$ and lies outside the $1$-descendants of $R$.

At the head, $p_0(H)=p_1(H)=p_2(H)=R$.
Thus $t=2$, $b=0$, $B_0=(R,U,V)$, and $\Delta_0=\Delta_1=1$.
All three columns are copied, including $V$, whose second coordinate is unmarked.

| Column in $B_0$ | Rows that increase | Column in $B_1$ | Column in $B_2$ |
|---|---|---|---|
| $R=(0,0,0)$ | $0,1$ (first column of the block) | $(1,1,0)$ | $(2,2,0)$ |
| $U=(1,1,1)$ | $0,1$ | $(2,2,1)$ | $(3,3,1)$ |
| $V=(2,0,0)$ | $0$ | $(3,0,0)$ | $(4,0,0)$ |

Since $A[1]$ is $B_0B_1$, it is $(0,0,0)(1,1,1)(2,0,0)(1,1,0)(2,2,1)(3,0,0)$.
For $A[2]$, append in order the three columns listed in the last column of the table.

**Where do the new nodes attach?** Write $R',U',V'$ for the three nodes of $B_1$.
Their $0$-parents are $p_0(R')=R$, $p_0(U')=R'$, and $p_0(V')=U'$.
In the ordinary tree $R'$ takes the place of the cut head $H$, and both edges inside the copy reproduce those of the original.
In row $1$, $p_1(R')=R$ and $p_1(U')=R'$, while $V'$ still has no $1$-parent.
In row $2$, the label of $R'$ is $0$, so $p_2(R')$ is undefined.
We choose **the block to copy** once. We read **its connections to the preceding block** separately in each row. [Hunter, Lemma 2.5][bm]

<!-- page -->

### Exercise 3. What gets copied in five columns?

Rename $R,U,V,H$ in the previous example as $a,b,c,h$, and insert $d=(3,1,0)$ between $c$ and the head $h$.
Here $h$ is the name of the last node.
The nodes $b$ and $h$ have the same coordinates and occupy different positions.

$$
M=\begin{array}{c|ccccc}
 &a&b&c&d&h\\ \hline
\text{row }0&0&1&2&3&1\\
\text{row }1&0&1&0&1&1\\
\text{row }2&0&1&0&0&1
\end{array}
$$

**The block to copy.** The first coordinate of $h$ is $1$.
Scanning left through $d,c,b,a$ gives first coordinates $3,2,1,0$. The first smaller value occurs at $a$.
Hence $p_0(h)=a$.
The second and third coordinates of $a$ are also smaller than those of $h$, so $p_1(h)=p_2(h)=a$.
The cut row is $t=2$.
All four columns from $a$ to just before $h$ form $B_0=(a,b,c,d)$.

**The entries that increase.** Rows $0$ and $1$ both have increment $1-0=1$.
Along the $0$-parent chain $d\to c\to b\to a$, all four nodes reach $a$, counting $a$ itself.
The $1$-parent relation has two chains, $b\to a$ and $d\to c$.
The middle entry of $c$ is $0$, so the latter chain ends there.
Thus only the middle entries of $a,b$ increase.
Row $2$ is the cut row, so none of its entries increases.

$$
B_0=\begin{pmatrix}0&1&2&3\\0&1&0&1\\0&1&0&0\end{pmatrix},\qquad
D=\begin{pmatrix}1&1&1&1\\1&1&0&0\\0&0&0&0\end{pmatrix}.
$$

**One copy and two copies.** Each group of columns between vertical rules is a single block.
For $M[1]$, append $B_0+D$ to the right of $B_0$.
For $M[2]$, cut the same head $h$ and append $B_0+D$ followed by $B_0+2D$.
Taking a second expansion in $M[1][1]$ would cut the new head $d'$.

$$
M[1]=\left(\begin{array}{cccc|cccc}
0&1&2&3&1&2&3&4\\
0&1&0&1&1&2&0&1\\
0&1&0&0&0&1&0&0
\end{array}\right),\qquad
M[2]=\left(\begin{array}{cccc|cccc|cccc}
0&1&2&3&1&2&3&4&2&3&4&5\\
0&1&0&1&1&2&0&1&2&3&0&1\\
0&1&0&0&0&1&0&0&0&1&0&0
\end{array}\right).
$$

**Calculator input.** Run the two lines separately to compare the two expansions of the same $M$. [yaBMS][yabms] · [Fish’s calculator][fish]

- One copy, $M[1]$  `(0,0,0)(1,1,1)(2,0,0)(3,1,0)(1,1,1)[1]`
- Two copies, $M[2]$  `(0,0,0)(1,1,1)(2,0,0)(3,1,0)(1,1,1)[2]`

In Fish’s detailed output, `Delta` gives the increment for each row and `C` marks the cells to which it applies.
Multiplying them entry by entry gives the matrix $D$ above.

<!-- page -->

### Exercise 3. The 0-parent forest

Figures 5–7 show the same three states.
The matrix $M$ is the state before the cut. The matrices $M[1]$ and $M[2]$ are the states just after appending one and two copies, respectively.
The first copy has nodes $a',b',c',d'$ and the second has nodes $a'',b'',c'',d''$.
Each arrow points from a child to its immediate parent in the indicated row.

~~~mermaid
flowchart TB
  subgraph s0["M"]
    direction BT
    v0n0(("a"))
    v0n1(("b"))
    v0n2(("c"))
    v0n3(("d"))
    v0n4(("h"))
    v0n1 --> v0n0
    v0n2 --> v0n1
    v0n3 --> v0n2
    v0n4 --> v0n0
  end
  subgraph s1["M[1]"]
    direction BT
    v1n0(("a"))
    v1n1(("b"))
    v1n2(("c"))
    v1n3(("d"))
    v1n4(("a′"))
    v1n5(("b′"))
    v1n6(("c′"))
    v1n7(("d′"))
    v1n1 --> v1n0
    v1n2 --> v1n1
    v1n3 --> v1n2
    v1n4 --> v1n0
    v1n5 --> v1n4
    v1n6 --> v1n5
    v1n7 --> v1n6
  end
  subgraph s2["M[2]"]
    direction BT
    v2n0(("a"))
    v2n1(("b"))
    v2n2(("c"))
    v2n3(("d"))
    v2n4(("a′"))
    v2n5(("b′"))
    v2n6(("c′"))
    v2n7(("d′"))
    v2n8(("a″"))
    v2n9(("b″"))
    v2n10(("c″"))
    v2n11(("d″"))
    v2n1 --> v2n0
    v2n2 --> v2n1
    v2n3 --> v2n2
    v2n4 --> v2n0
    v2n5 --> v2n4
    v2n6 --> v2n5
    v2n7 --> v2n6
    v2n8 --> v2n4
    v2n9 --> v2n8
    v2n10 --> v2n9
    v2n11 --> v2n10
  end
  s0 ~~~ s1 ~~~ s2
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n4 cut
  classDef one fill:#E2F2EA,stroke:#26715C,color:#174B3E
  class v1n4,v1n5,v1n6,v1n7,v2n4,v2n5,v2n6,v2n7 one
  classDef two fill:#E7EDF9,stroke:#516D9F,color:#2B4474
  class v2n8,v2n9,v2n10,v2n11 two
~~~

**Figure 5.** The $0$-parent relation. In $M$, $h$ is attached to $a$. In $M[1]$, $a'$ is attached there in its place. In $M[2]$, $a''$ starts a new branch at $a'$.

**Why the first copy takes the place of $h$.** The first column $a$ itself satisfies the increment condition for every $r<t$.
Its first copy therefore has $a'_r=a_r+(h_r-a_r)=h_r$ in each of these rows.
The columns to the left of $a'$ are exactly those that were to the left of $h$ before the cut.
Equal first coordinates give the same $0$-parent. For the $1$-parent, we compare the same second coordinate along the same $0$-parent chain, so again the parents agree.
In general, this induction applies to every row $r<t$.
Here $p_0(a')=p_0(h)=a$ and $p_1(a')=p_1(h)=a$. [Hunter, Definition 1.1 and Lemma 2.5][bm]

**Where the second copy attaches.** The first coordinate of $a''$ is $2$.
The nodes immediately to its left, $d',c',b',a'$, have first coordinates $4,3,2,1$ in that order, so $p_0(a'')=a'$.
The longest chain is therefore $d''\to c''\to b''\to a''\to a'\to a$, which has five edges.
In this example the first coordinates of the $k$th block are $k,k+1,k+2,k+3$.
Each additional block attaches its first node to the first node of the preceding block, so the maximum $0$-depth in $M[n]$ is $n+3$.

<!-- page -->

### Exercise 3. The 1-parent and 2-parent forests

~~~mermaid
flowchart TB
  subgraph s0["M"]
    direction BT
    v0n0(("a"))
    v0n1(("b"))
    v0n2(("c"))
    v0n3(("d"))
    v0n4(("h"))
    v0n1 --> v0n0
    v0n3 --> v0n2
    v0n4 --> v0n0
  end
  subgraph s1["M[1]"]
    direction BT
    v1n0(("a"))
    v1n1(("b"))
    v1n2(("c"))
    v1n3(("d"))
    v1n4(("a′"))
    v1n5(("b′"))
    v1n6(("c′"))
    v1n7(("d′"))
    v1n1 --> v1n0
    v1n3 --> v1n2
    v1n4 --> v1n0
    v1n5 --> v1n4
    v1n7 --> v1n6
  end
  subgraph s2["M[2]"]
    direction BT
    v2n0(("a"))
    v2n1(("b"))
    v2n2(("c"))
    v2n3(("d"))
    v2n4(("a′"))
    v2n5(("b′"))
    v2n6(("c′"))
    v2n7(("d′"))
    v2n8(("a″"))
    v2n9(("b″"))
    v2n10(("c″"))
    v2n11(("d″"))
    v2n1 --> v2n0
    v2n3 --> v2n2
    v2n4 --> v2n0
    v2n5 --> v2n4
    v2n7 --> v2n6
    v2n8 --> v2n4
    v2n9 --> v2n8
    v2n11 --> v2n10
  end
  s0 ~~~ s1 ~~~ s2
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n4 cut
  classDef one fill:#E2F2EA,stroke:#26715C,color:#174B3E
  class v1n4,v1n5,v1n6,v1n7,v2n4,v2n5,v2n6,v2n7 one
  classDef two fill:#E7EDF9,stroke:#516D9F,color:#2B4474
  class v2n8,v2n9,v2n10,v2n11 two
~~~

**Figure 6.** The $1$-parent relation. Before the cut, $b$ and $d$ both have depth $1$. With one copy, $b'\to a'\to a$ has depth $2$ and $d'\to c'$ has depth $1$. With two copies, $b''\to a''\to a'\to a$ has depth $3$, while $d''\to c''$ still has depth $1$. Each of $c,c',c''$ is the root of its own tree.

~~~mermaid
flowchart TB
  subgraph s0["M"]
    direction BT
    v0n0(("a"))
    v0n1(("b"))
    v0n2(("c"))
    v0n3(("d"))
    v0n4(("h"))
    v0n1 --> v0n0
    v0n4 --> v0n0
    v0n2 ~~~ v0n3
  end
  subgraph s1["M[1]"]
    direction BT
    v1n0(("a"))
    v1n1(("b"))
    v1n2(("c"))
    v1n3(("d"))
    v1n4(("a′"))
    v1n5(("b′"))
    v1n6(("c′"))
    v1n7(("d′"))
    v1n1 --> v1n0
    v1n5 --> v1n4
    v1n2 ~~~ v1n3
    v1n6 ~~~ v1n7
  end
  subgraph s2["M[2]"]
    direction BT
    v2n0(("a"))
    v2n1(("b"))
    v2n2(("c"))
    v2n3(("d"))
    v2n4(("a′"))
    v2n5(("b′"))
    v2n6(("c′"))
    v2n7(("d′"))
    v2n8(("a″"))
    v2n9(("b″"))
    v2n10(("c″"))
    v2n11(("d″"))
    v2n1 --> v2n0
    v2n5 --> v2n4
    v2n9 --> v2n8
    v2n2 ~~~ v2n3
    v2n6 ~~~ v2n7
    v2n10 ~~~ v2n11
  end
  s0 ~~~ s1 ~~~ s2
  classDef cut fill:#FBE9DF,stroke:#9C482B,color:#682D16
  class v0n4 cut
  classDef one fill:#E2F2EA,stroke:#26715C,color:#174B3E
  class v1n4,v1n5,v1n6,v1n7,v2n4,v2n5,v2n6,v2n7 one
  classDef two fill:#E7EDF9,stroke:#516D9F,color:#2B4474
  class v2n8,v2n9,v2n10,v2n11 two
~~~

**Figure 7.** The $2$-parent relation. After expansion, each block contains a single edge corresponding to $b\to a$. The nodes corresponding to $c$ and $d$ are isolated. Each block thus forms a separate forest.

**The parent in the cut row.** The row-$2$ entry of $a'$ is $0$, the value at the original $a$, so $a'$ is a new root in this row.
In general, if the starting node $R=p_t(h)$ has a $t$-parent $q$, then the first copy $R'$ also attaches to $q$ and is a sibling of $R$.
Indeed, in the search for the $t$-parent, every candidate encountered before $R$ has a row-$t$ value at least as large as that of the old head.
The row-$t$ value of $R'$ equals that of $R$, so the search skips $R$ as well and then examines the same candidates that determined the parent of $R$. [Hunter, Definition 1.1][bm]

For the same node $d''$, the distances to the roots of its trees in the three figures are $5,1,0$, respectively.
These distances give the last column $(5,1,0)$ of $M[2]$.

<!-- page -->

## 7. Patterns of resemblance and stability

Order the column indices from left to right and draw the ancestor relations row by row.
The matrix then gives a finite relational structure $(\{0,\cdots,w-1\},<,\prec_0,\cdots,\prec_{h-1})$.
When $j$ points to its parent $i$ in a diagram from Section 6, we write $i\prec_r j$ for the ancestor relation. The ancestor comes first in the ordered pair.
One way to prove that expansion is well-founded is to assign an ordinal $f(i)$ to each column and realize each arrow by an elementarity relation between ordinals.
The two interpretations use elementarity in different structures.

### Finite diagrams in Carlson’s patterns of resemblance

For his *patterns of resemblance* (PoR) of order one, Carlson uses the structure $\mathcal R_1$ with ordinal order, the graph of addition, and a relation $\le_1^{\mathrm C}$.
The relation is defined inductively along initial segments of the ordinals so that the following holds in the language that includes the relation itself.

$$
\alpha\le_1^{\mathrm C}\beta\quad\Longleftrightarrow\quad \mathcal R_1\!\upharpoonright\!\alpha\ \preceq_{\Sigma_1}\ \mathcal R_1\!\upharpoonright\!\beta.
$$

Given a finite set of parameters $X$ in the smaller initial segment, we can express a finite relational diagram realized in the larger segment by an existential formula.
By $\Sigma_1$-elementarity, the same diagram has witnesses in the smaller segment.
For patterns of resemblance of order two, the language includes both $\le_1^{\mathrm C},\le_2^{\mathrm C}$ and records $\Sigma_1$- and $\Sigma_2$-elementarity between initial segments.
In koteitan’s direct interpretation of BM4, the pure structure $(\mathrm{Ord},\le,\le_1,\cdots,\le_h)$ carries only the order and $h$ elementary-substructure relations.
The relation $<_{r+1}$ realizes the ancestor arrows in row $r$. [Carlson, order one][carlson1] · [Carlson, order two][carlson2] · [PoR interpretation of finite-row BM4][porbms]

### Stable realizations in the constructible hierarchy

Hunter uses the structures $(L_\alpha,\in)$.
Write $\alpha\triangleleft_r\beta$ to mean that $\alpha<\beta$ and $L_\alpha\prec_{\Sigma_{r+1}}L_\beta$.
A **stable realization** of $A$ is a strictly increasing map $f\colon w\to\mathrm{Ord}$ satisfying the following implication.

$$
i\prec_r j\quad\Longrightarrow\quad f(i)\triangleleft_r f(j).
$$

The definition requires preservation of the indicated arrows.
Additional elementarity relations may hold between ordinals even where the diagram has no arrow.
For example, Figure 4 requires $f(R)\triangleleft_2 f(H)$ and $f(U)\triangleleft_0 f(V)$.
The former gives $\Sigma_3$-elementarity and therefore includes both lower levels. [Hunter, stable realizations in Theorem 2.7][bm]

In 2021 Hunter pointed out the correspondence between rowwise ancestry and PoR relations. In 2022 Renrui Qi applied this viewpoint to the BMS termination problem.
In a later account, Qi explains the connection between BMS and PoR in terms of downward reflection. [Qi’s retrospective account][qibg]
Hunter’s paper gives the reflection lemma using stability and the proof of well-orderedness. [Hunter’s paper][bm]

<!-- page -->

### Why adding blocks lowers the height of a realization

The height $h$ counts the rows of a matrix. For its realizations, we measure height by the least possible **strict ordinal upper bound**.
More precisely, $o(A)$ is the least $\xi$ such that some stable realization takes all its values below $\xi$.
For any given realization $f$ of a nonempty finite matrix, the least strict upper bound is $f(H)+1$.
Set $o(\varnothing)=0$ for the empty matrix. [Hunter, Theorem 2.7][bm]

Choose a realization attaining $o(A)$, and put $\beta=f(H)$ and $\alpha=f(b)$.
Since $b=p_t(H)$, we have $\alpha\triangleleft_t\beta$.
Let $X$ be the set of values on $G$ and $Y$ the set of values on $B_0$. Then $X\subseteq\alpha$ and $Y\subseteq[\alpha,\beta)$.
We need **a new realization $Y'$ above $X$ and below $\alpha$** that preserves the order on $Y$ and the finitely many required stability relations.

**The three kinds of arrows that reflection must preserve.** Let $u\mapsto u'$ be the order-preserving correspondence from $Y$ to $Y'$.
In the range $\omega<\alpha\triangleleft_t\beta<\sigma$, Hunter’s Lemma 2.6 gives the arrows in the table.
Here $\sigma$ is the least ordinal for which there is an $\eta>\sigma$ with $\sigma\triangleleft_r\eta$ for every $r$.

| Existing arrow | Required new arrow |
|---|---|
| $x\triangleleft_r u$, $x\in X$, $u\in Y$ | $x\triangleleft_r u'$ |
| $u\triangleleft_r v$, $u,v\in Y$ | $u'\triangleleft_r v'$ |
| $u\triangleleft_s\beta$, $u\in Y$, $s<t$ | $u'\triangleleft_s\alpha$ |

Using $X$ as parameters, the proof expresses all the required finite relations together in a $\Sigma_{t+1}$ existential statement.
The set $Y$ is a witness in $L_\beta$, so elementarity gives a witness $Y'$ in $L_\alpha$.
The condition $s<t$ in the last line is where reflection meets the increment rule of Section 6.
In Figure 4, $t=2$ and $R$ is both the $0$- and the $1$-parent of the head $H$.
Moving the value of $R$ to an $\alpha'$ below $\alpha$ requires $\alpha'\triangleleft_0\alpha$ and $\alpha'\triangleleft_1\alpha$.
This corresponds to $R$ becoming the $0$- and the $1$-parent of the first node $R'$ of the next block in $A[1]$.
Row $2$ imposes no such link. [Hunter, Lemmas 2.5(iii) and 2.6][bm]

**One expansion.** Keep $X$ on $G$, assign the lowered values $Y'$ to $B_0$, and assign the old values $Y$ to the new block $B_1$.
In the matrix, the new block is appended on the right.
The ordinal interpretation **keeps the old values on the rightmost block and inserts a lower realization before it**.

| Matrix | Values on the prefix $G$ | Values on $B_0$ | Values at the right end |
|---|---|---|---|
| $A$ before the cut | $X$ | $Y$ | $\beta$ at the head $H$ |
| $A[1]$ after expansion | $X$ | $Y'$ | $Y$ on the new block $B_1$ |

Repeating this construction gives a realization of $A[n]$ with every value below $\beta$, the old value of the head.
For a parentless head, or when $n=0$, it suffices to delete the endpoint.
Consequently $o(A[n])\le\beta<o(A)$ for every nonempty standard $A$.
The order on standard matrices is generated by expansion and agrees with lexicographic comparison, so this decrease proves that BM4 is well-ordered. [Hunter, Theorem 2.7][bm]

The feature shared with PoR is **downward reflection of a finite relational structure over fixed parameters**.
Once this reflection is available, either in initial segments of $L$ or in a pure structure of Carlson’s kind, both interpretations give decreasing ordinal values in the same way.
Determining the exact order type of full BM4, or identifying it with the proof-theoretic ordinal of a particular theory, requires a separate comparison in both directions. [Finite-row reflection and termination theorem][porbms]

<!-- page -->

### References and calculators

1. Laurie Kirby and Jeff Paris, *Accessible Independence Results for Peano Arithmetic*, Bulletin of the London Mathematical Society 14 (1982), 285–293. The game appears on pp. 286–287 and the ordinal assignment on p. 292. [Article][kp]
2. Rachel Hunter, *Well-Orderedness of the Bashicu Matrix System*, arXiv:2307.04606, v3 (2024). Definition 1.1 gives BM4. Lemmas 2.1–2.5 treat the order and ancestry. Lemma 2.6 and Theorem 2.7 treat reflection and well-orderedness. [Full text][bm]
3. P進大好きbot, “ペア数列の停止性” (*Termination of Pair Sequences*, 2018). A proof of termination for the two-row system using Buchholz’s notation. Naruyoko’s subsequent result identifies the range of the correspondence for standard pair sequences. [Original text][pss] · [Subsequent theorem and formalization][trans]
4. Timothy J. Carlson, *Elementary Patterns of Resemblance*, Annals of Pure and Applied Logic 108 (2001), 19–77. [Author’s text][carlson1] · [Published version](https://doi.org/10.1016/S0168-0072(00)00040-3)
5. Timothy J. Carlson, *Patterns of Resemblance of Order 2*. See the definition of $\mathcal R_2$ in the opening pages. [Author’s manuscript][carlson2]
6. ReflectingOrdinal, [*A proof of termination of BMS*][reflecting]. Googology Wiki, 16 February 2022.
7. koteitan, *Termination Proof of the Bashicu Matrix System for Every Number of Rows via $\Sigma_n$-Elementary Substructures*. Gives the $\mathcal R_h$ labels, finite reflection, and the termination theorem for a fixed number of rows. [Mathematical exposition and guide to the Lean code][porbms]
8. Bashicu’s BM4 BASIC program and Fish’s **basmat** calculator. [BM4 program][code] · [basmat instructions](https://kyodaisuu.github.io/basmat/) · [Online calculator][fish]
9. koteitan, **yaBMS**. A calculator that performs one BM4 expansion on a given matrix. [Online calculator][yabms] · [Source code](https://github.com/koteitan/yaBMS)

[kp]: https://doi.org/10.1112/blms/14.4.285
[bm]: https://arxiv.org/html/2307.04606v3
[pss]: https://googology.fandom.com/ja/wiki/ユーザーブログ:P進大好きbot/ペア数列の停止性
[trans]: https://github.com/koteitan/pss-proof/tree/main/bijectivity
[carlson1]: https://people.math.osu.edu/carlson.6/research/patterns.pdf
[carlson2]: https://people.math.osu.edu/carlson.6/research/patternstwofinal.pdf
[porbms]: https://github.com/koteitan/bms-elem-pattern/blob/main/proof/bms/README-en.md
[code]: https://github.com/kyodaisuu/basmat/blob/master/basic/BM4.yab
[yabms]: https://koteitan.github.io/yaBMS/js/
[fish]: https://gyafun.jp/ln/basmat.cgi
[reflecting]: https://googology.fandom.com/wiki/User_blog:ReflectingOrdinal/A_proof_of_termination_of_BMS
[qibg]: https://github.com/QiRenrui/basic-laver-pattern/blob/main/laver-tables-background.md
