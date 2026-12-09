# Goucher 상한과 메타이론의 약화

상대적 하이퍼점프, 가산 부호화 β-모형, 그리고 아직 필요한 실행 정리

원본은 Adam P. Goucher의 [z2_eq_bm4, 커밋 fd800ec][wm-repo]이다. 아래의 약화 논증은 그 상한 증명에 대한 재구성이다.

## 1. 약한 이론에서 증명하려는 명제

기초이론을 $\mathsf T=\Pi^1_1\text{-}\mathsf{CA}_0$로 두자. $B$는 엄격한 전개 순서 $\prec$가 주어진 생성 BM4 행렬들의 가산 표시이고, $B_{<b}=\{a\in B:a\prec b\}$이다. $\operatorname{Pres}(\varphi,D,R)$는 $\varphi$가 재귀적 선형순서 $R$의 산술적 비교식이고 $D$가 $Z_2\vdash M_\varphi$의 유도라는 뜻이다. $M_\varphi$는 모든 비공집합에 $R$-최소원이 있다는 문장이다. 약화의 목표는 다음 **부호화된 조건부 상한**의 전칭폐포다.

$$
\mathsf T+\mathrm{WO}(B)\ \vdash\ \operatorname{Pres}(\varphi,D,R)\ \to\ \exists f\;[f:(\mathbb N,R)\hookrightarrow B_{<E_{V+3}}].
$$

$\mathrm{WO}(B)$에는 주어진 엄격한 선형순서의 정초성을 포함시킨다. $f$는 자연수 쌍들의 집합으로 부호화한다. $V$는 $\varphi,D$만으로 먼저 정해져야 한다. 원본의 수치 상한까지 보존하려면 `proofCap`과의 대응도 보이면 된다. $Z_2$의 상한 서수에 대한 부등식만을 위해서는 증명별로 균일하게 정해지는 어떤 유한 seed 높이로도 충분하다.

**현재의 판단.** 비접근점 집합을 만드는 데 필요한 comprehension의 복잡도는 계산할 수 있다. 또한 실행을 적절히 부호화했다는 가정 아래, 매장까지 얻는 약한 이론의 논증을 제시할 수 있다. 남은 핵심은 원본에서 만들어지는 **모든 닫힌 명령에 대해** 그 부호화와 한 단계 보존을 $\mathsf T+\mathrm{WO}(B)$ 안에서 증명하는 것이다. 이 문서는 그 가정을 명시한 조건부 논증이다. Goucher의 Lean 정리가 증명한 범위는 `embedMinimum`의 형식에서 확인할 수 있다. [원본 매장 정리][wm-embed]

### 원본에서 서로 다른 두 모형 의존성

**순서의 정초성.** `Presentation.wellFounded`는 먼저 전체 표준 모형 $(\mathbb N,\mathcal P(\mathbb N))$이 $Z_2$를 만족한다는 정리로 $D$의 결론을 참으로 만든다. 그 뒤 $Y=\{x:\neg\mathrm{Acc}_R(x)\}$에 최소원리를 적용한다. 반면 증명별 매장 정리에는 $R$의 정초성 가정이 없다. 매장과 $\mathrm{WO}(B)$를 얻으면 $\mathrm{WO}(R)$를 역으로 도출할 수 있다. [표준 모형의 사용][wm-presentation]

**컴파일과 실행.** 생산자는 할당 $\eta$의 값과 매개변수별 명령 몸체에 의존한다. 원본에서 집합 매개변수의 값은 임의의 실수 $Y\subseteq\mathbb N$이다. 산술 공리의 생산자도 `fullModel_models`를 호출한다. 다만 바로 위의 일반 정리 `sentence`의 전제는 해당 산술 문장 하나의 국소적 참이다. 이 차이가 실제로 약화할 수 있는 첫 지점이다. [표준 모형의 comprehension][wm-model] · [산술 공리의 두 정의][wm-arith]

## 2. 하이퍼점프와 가산 β-모형이 담당하는 일

### 비접근점 집합의 존재

$R$과 필요한 실수 매개변수들의 합을 $X$라 하자. $R$이 $X$에서 계산 가능하거나 산술적으로 정의된다고 하자. $x$가 비접근점이라는 조건을 다음처럼 적는다.

$$
x\in W_R\quad\longleftrightarrow\quad \exists p:\mathbb N\to\mathbb N\;\bigl[p(0)=x\ \land\ \forall i\;(p(i+1)R p(i))\bigr].
$$

이는 $X$에 상대적인 $\Sigma^1_1$ 조건이다. 동치로, $x$에서 시작하는 유한 $R$-하강열의 트리에 무한 가지가 있다는 뜻이다. 상대적 하이퍼점프 $\mathcal O^X$는 이 질문을 균일하게 판정할 수 있다. 따라서 $\mathsf T$에서 $W_R$와 그 여집합을 만들 수 있다. $x\in W_R$이면 가지의 첫 항을 버려 $yRx$인 $y\in W_R$를 얻는다. $W_R$가 비어 있지 않다면 이 집합에 대한 최소원리와 모순이다.

이 관찰은 **최소원리를 $W_R$에 적용할 권한**과 **$W_R$의 존재**가 서로 다른 전제임을 보여준다. 원본은 전자를 $Z_2$ 전체에 대한 표준 모형 건전성에서 얻는다. 하이퍼점프로 직접 확보한 것은 후자다. $D$가 사용한 임의의 이차 comprehension의 참까지 $\mathcal O^X$로 판정할 수 있다고 가정하면 이 두 전제가 섞인다. [원본의 최소원리 적용][wm-presentation] · [하이퍼점프의 판정 범위][wm-suzuki]

### 하이퍼점프 하나에서 얻는 국소적 선택

$M=(\mathbb N,\{(M)_i:i\in\mathbb N\})$이 가산 부호화 $\beta$-모형이라는 말은, 그 안의 매개변수에 대한 $\Sigma^1_1$ 문장의 참을 외부와 일치하게 판정한다는 뜻이다. $\mathsf{ACA}_0$ 위에서 $\mathcal O^X$의 존재는 $X$를 포함하는 그런 $M$의 존재와 동치다. 실제로 $M$의 코드를 $\mathcal O^X$에서 계산 가능하게 고를 수 있다. 여기서 $M$에 맡기는 일은 **산술 조건을 만족하는 다음 실행 증인 하나를 찾는 것**이다. $M\models Z_2$라는 전제를 요구하지 않는다. [Simpson, VII.2][wm-simpson] · [Lutz–Walsh, 명제 3.2–3.3과 정리 1.1의 증명][wm-lutz]

한 번의 반증 시도에서 고정한 모든 실수 입력을 $X$에 포함시켜야 한다. 예를 들어 아래에서 가정할 역방향 매장 $g$는 그 시도의 매개변수다. 따라서 $X$에 $g$까지 합쳐서 $M$을 택한다. 입력마다 상대적 하이퍼점프를 허용한다는 것이 $\Pi^1_1$-comprehension의 역할이다. 뒤에 주어질 임의의 실수까지 한 번에 처리하는 고정 오라클을 전제하는 것은 아니다.

### 구성가능 우주에서 선택하는 대안

집합론적 대응 이론 $\mathsf T^{\mathrm{set}}$으로 옮겨 $L[X]$의 표준 정렬로 증인을 택할 수도 있다. $X$에는 외부의 $R$이나 $g$도 담는다. $L[X]$에서 찾은 매장 $f$가 주어진 두 순서를 보존한다는 사실은 같은 자연수를 가진 외부에서도 확인할 수 있다. 문제는 그 안에서 필요한 국소 증인이 존재하며 이들을 하나의 집합으로 모을 수 있음을 보이는 것이다. 필요한 분리ㆍ수집, 국소 명제의 절대성, 원래 이론으로의 해석이나 보존성을 정해야 이 대안이 완성된다. 아래의 가산 모형 논증은 더 좁은 범위의 선택만을 요구한다.

## 3. 아직 필요한 부호화 정리와 그 조건부 귀결

**균일한 한 단계 실행 보조정리(목표).** $\mathsf T+\mathrm{WO}(B)$ 안에서, 유한 증명 $D$와 비교식으로부터 seed 상한 $b=E_{V+3}$와 초기 실행의 부호를 만든다고 하자. 다음을 증명할 수 있어야 한다.

1. **상태 판독.** 인증된 유한 실행 이력의 코드 $H$에서 현재 행렬 $A(H)\in B_{<b}$, 다음 명령의 종류와 요청 대상, 이전 응답들을 균일하게 읽는다. 초기 이력에는 이전 응답이 없다.
2. **후속 증인.** 컴파일 자료와 고정 매개변수를 $X$에 넣는다. 합법적인 답 $a$마다 다음 인증된 이력과 유한 전개 및 보존 증거를 한 실수 $W$에 담아 $\exists W\,\theta(X,H,a,W)$로 표현한다. $\theta$는 **고정된 산술식**이다. 기초이론에서 증인의 존재를 증명하고, $\theta$를 만족하는 증인을 택할 때마다 다음 상태의 판독 및 인증이 유지되고 $A(H')\prec A(H)$임을 증명한다.
3. **요청의 출처.** 내부 명령에는 하나의 응답, `first`에는 임의의 자연수, `next`가 $z$를 물을 때에는 $yRz$인 모든 $y$가 합법적이다. 마지막 경우 $z$는 반드시 이전 응답 중 하나다. 원본이 보이는, 응답 전에 후속 세계가 고정된다는 더 강한 성질도 보존할 수 있으나 아래 귀류에는 답별 엄격 하강이면 충분하다.

원본 Lean에는 고차 타입의 상태에 대한 `execute`, `Successors`, `nextAuthorized`가 있다. 위 목표의 추가 내용은 **실수로 표시한 상태, 산술적인 인증, 그 인증의 약한 이론 내부에서의 보존**이다. 단순히 `noncomputable`을 지우는 문제로 환원되지 않는다. [후속 상태의 원본 형식][wm-execute] · [출처 정리][wm-origin]

### 보조정리를 가정하면 무한 실행을 어떻게 선택하는가

입력 $X$와 초기 상태 코드를 포함하는 가산 부호화 $\beta$-모형 $M$을 고른다. $H,a$가 모형 안에 있고 $a$가 합법적이면, 외부에서 참인 $\exists W\,\theta(X,H,a,W)$에 대해 어떤 단면 $(M)_j$가 증인이 된다. 고정된 산술식 $\theta$의 참은 절대적이다. 따라서 $\theta(X,H,a,(M)_j)$를 만족하는 **가장 작은 자연수 인덱스 $j$**를 고른다. $H'$를 증인과 함께 부호화하거나 산술적으로 꺼내면 다음 단계의 매개변수도 모형 안에 있다.

응답 방책이 현재 이력과 고정 자료에서 산술적으로 계산되고 합법적이라고 하자. 외부 기초이론에서 $M$을 매개변수로 산술적 comprehension과 자연수 재귀를 쓰면 위 최소 인덱스들을 차례로 연결한 실행열이 생긴다. 이 실행열 전체가 다시 $M$의 원소일 필요는 없다. **국소 증인들을 $\omega$회 연결하는 데 선택공리가 필요해 보이는 자리**를 이렇게 처리한다.

따라서 여기서 “하이퍼점프 하나”의 정확한 용도는 고정 입력에 대한 $M$의 존재를 확보하는 것이다. 실행열을 추출할 때는 $M$에 상대적인 산술적 연산도 허용한다. 만일 모든 상태와 증인이 이미 자연수로 부호화되고 후속 후보의 판정도 산술적이라면, 가장 작은 수 증인을 선택하는 것만으로 같은 연결이 가능하다. 더 약한 기초이론의 가능성은 이런 부호화를 얼마나 멀리 수행할 수 있는지에 달려 있다.

## 4. 역방향 매장으로 원래의 최소화를 우회한다

이 절에서는 바로 앞의 부호화 보조정리를 가정한다. $S=B_{<b}$라 쓰고 초기 행렬에서 시작하는 실행의 행렬들을 $A_0,A_1,\cdots$로 표시한다. 실제 실행이 한 단계 늘 때마다 $A_{i+1}\prec A_i$이며 모두 $S$에 놓인다.

### 먼저 $R$의 정초성을 얻는다

무한 $R$-하강열 $u_0,u_1,\cdots$가 있다고 가정하자. 이를 고정 매개변수에 넣고 `first`에는 $u_0$로 답한다. `next`가 $z$를 물으면 $z$는 앞서 답한 $u_j$이므로 $u_{j+1}$로 답한다. 필요하면 해당 출현의 인덱스도 이력에 기록한다. 그러면 내부 명령을 포함하여 매 단계에 합법적 응답이 있고, 3절에 의해 무한 실행과 무한 BM4 하강열이 생긴다. $\mathrm{WO}(B)$에 모순이므로 $\mathrm{WO}(R)$이다. 이 경로에서는 $W_R$를 만들거나 $D$의 표준 모형 건전성을 호출할 필요가 없다.

### 이제 $S$가 $R$에 매장된다고 가정한다

엄격한 순서매장 $g:S\hookrightarrow R$이 있다고 가정한다. 이번에는 $g$를 포함시켜 가산 $\beta$-모형을 고른다. **시각 $i$에 수를 요구받을 때마다 현재 행렬의 상 $g(A_i)$로 답한다.** `first`에는 임의의 자연수가 허용된다. `next`가 $x$를 물으면, 출처 정리에 의해 어떤 $j<i$의 실제 응답 $x=g(A_j)$가 있다. 따라서

$$
x=g(A_j),\qquad A_i\prec A_j\quad\Longrightarrow\quad g(A_i)\,R\,x.
$$

이 답 역시 합법적이다. 내부 명령도 진행할 수 있으므로 3절은 무한열 $A_0\succ A_1\succ\cdots$를 준다. $\mathrm{WO}(B)$와 모순이다. 특히 $S$ 전체에서 $R$로 가는 엄격한 순서매장은 없다. $g$는 여기서 가정한 **외부 응답 방책의 매개변수**다. 원본의 최소원소 원리 소비자에는 $g$가 들어가지 않는다.

이제 $S$와 $R$가 모두 가산 정렬순서이므로 $\mathsf{ATR}_0$의 비교정리를 적용한다. 한쪽은 다른 쪽의 초기구간과 동형이고, $S$가 $R$의 초기구간과 동형인 가능성은 방금 배제했다. 따라서 $R$은 $S$의 진초기구간과 동형이며, 특히 원하는 $R\hookrightarrow S$를 얻는다. 이것은 Goucher의 `atTip` 최소화를 대체하는 **조건부 재구성**이다. 비교정리를 적용하기 전에 $\mathrm{WO}(R)$를 확보한 이유도 여기에 있다. [정렬순서 비교정리][wm-compare] · [원본의 `atTip` 논증][wm-rank]

**무모순성에 대한 귀결.** 이 환원이 유한 증명 코드에 대해 균일하게 형식화되면 $\mathsf T+\mathrm{WO}(B)$에서 $\mathrm{Con}(Z_2)$도 따라온다. $Z_2$에 모순 증명이 있다면 자연수의 역순서 $R(y,x)\iff x<y$에 대한 $M_\varphi$의 증명을 만들 수 있다. 그런데 $0,1,2,\cdots$는 이 $R$의 무한 하강열이므로 위 첫 논증과 모순이다. 따라서 이 귀결 역시 3절의 보조정리에 의존한다.

## 5. 직접 최소화하는 방법과 남은 작업

### 유한 실행이 해석적으로 정의되면 원본도 보존된다

$Q(x,A)$를 “$x$에서 끝나는 유한 $R$-하강열과 호환되고 끝 행렬이 $A$인 인증된 유한 실행이 존재한다”로 두자. 호환성은 모든 수치적 응답이 그 열에 속한다는 뜻이다. 유한 실행과 인증서를 한 실수에 담아 $Q$를 매개변수에 대해 **균일한 $\Sigma^1_1$ 술어**로 표현하고, 부호화된 실행에 대해 한 칸 연장 보조정리를 보였다고 하자. 그러면 $\mathsf T$는 여집합을 통한 comprehension으로 $Q$의 그래프를 만든다. 다음은 $Q$에 상대적으로 산술적인 조건이다.

$$
f(x)=A\quad\longleftrightarrow\quad Q(x,A)\ \land\ \forall C\in B\,(C\prec A\to\neg Q(x,C)).
$$

각 단면이 비어 있지 않고 $B$가 정렬되므로 $f$의 그래프가 존재한다. 최소를 달성하는 실행은 해당 $x$에서만 하나 꺼내어 연장하면 된다. 모든 $x$의 실행 증인을 한꺼번에 선택할 필요는 없다. 이 방법은 원본의 $f$를 유지한다. 반면 4절의 비교법은 $Q$ 전체의 복잡도를 계산하지 않고도, 주어진 방책에 따라 진행하는 **국소적** 증인만으로 충분하다. 양쪽 모두 컴파일과 보존의 약한 형식화를 전제로 한다.

### 무엇을 실제로 다시 증명해야 하는가

- **집합 인자와 코드.** `all`의 몸체와 `alloc`의 분기 $p\mapsto B_p$는 Lean에서 메타수준의 함수다. 수와 집합 이름의 영역을 모두 $\mathbb N$으로 잡고 $n\in^I j$를 $n=j$로 읽는 구조를 생각할 수 있다. 모든 이름은 singleton을 나타내므로 $\{n:n=n\}$조차 이름이 없다. 이 구조는 실행에 쓸 이름을 제공하는 후보이며, 2절에서 증인을 꺼내는 $\beta$-모형과 역할이 다르다. 원천 공식, 매개변수, 명령 템플릿으로 **$D$에서 도달하는** 몸체들을 표시하고, 논리 공리ㆍ치환ㆍ계산이 그 표시를 보존하는지 보여야 한다. [일반 구조에서의 comprehension 생산자][wm-comp] · [이름 공급원][wm-names]
- **`fresh`와 `unpack`.** `fresh`가 읽는 선언은 원천 공식과 할당을 담고, `unpack`은 복사 뒤 이름을 바꾼다. 선언으로부터 타입 가족을 복원하고 복사 전후에 올바른 슬롯을 읽는다는 사실을 산술적으로 검증할 인증서가 필요하다. 임의의 고차 함수의 외연적 동일성을 직접 묻는다면 $\Sigma^1_1$ 복잡도 주장은 아직 정당화되지 않는다. 호출할 pivot까지의 유한 경로를 얻는 데 쓰는 BM4 정초성 귀납도 새 코드에 대해 정당화해야 한다. [선언과 복사의 보존][wm-directory] · [경로의 존재][wm-route]
- **귀납, 산술적 참과 선택.** 입력 $n$에 따른 귀납의 유한 배치를 코드로 만들고 그 타입과 등급을 일률적으로 검증해야 한다. 고정 산술식에서 거짓인 전칭문의 반례는 그 조건을 만족하는 최소 수로 택할 수 있다. 비교식의 코드까지 변할 때는 산술적 진리 술어를 균일하게 제공해야 한다. 수 양화만 있는 공식들의 만족 관계는 산술적 점프의 $\omega$회 반복으로 다룰 수 있다. 이 국소적 대체마다 원본 생산자의 행 상한과 보존 조건이 유지되는지 확인해야 한다. [산술적 반례의 선택][wm-counter]

**판정.** $\Pi^1_1$-comprehension은 비접근점 판정과 가산 $\beta$-모형에 의한 국소 선택을 충당하며, 정렬순서 비교는 이미 $\mathsf{ATR}_0$에서 가능하다. 목표 이론이 Goucher의 컴파일된 실행에 대해서도 3절의 보조정리를 증명하는지는 미해결이다. 이 판단은 $\mathrm{WO}(B)$를 가정한 상한에 관한 것이며, BM4 자체의 정렬성이나 반대 부등식의 메타이론을 정하는 결과로 확대되지 않는다.

[wm-repo]: https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0
[wm-embed]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicZ2Ranking.lean#L16-L55
[wm-presentation]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Comparison.lean#L16-L50
[wm-model]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/SchemaChallenge.lean#L90-L142
[wm-arith]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicArithmeticLeaves.lean#L199-L236
[wm-suzuki]: https://tohoku.repo.nii.ac.jp/record/2002595/files/240326-Suzuki-3500-1.pdf#page=27
[wm-simpson]: https://doi.org/10.1017/CBO9780511581007.008
[wm-lutz]: https://arxiv.org/pdf/1909.10603#page=5
[wm-execute]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicLinkedExecution.lean#L26-L91
[wm-origin]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicReceiptHistory.lean#L263-L273
[wm-compare]: https://doi.org/10.1016/0168-0072(90)90014-S
[wm-rank]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSourceRanking.lean#L77-L129
[wm-comp]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicSevenCompiler.lean#L104-L119
[wm-names]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDescriptorHeap.lean#L17-L29
[wm-directory]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicDeclarationHistory.lean#L19-L117
[wm-counter]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicArithmeticLeaves.lean#L126-L145
[wm-route]: https://github.com/apgoucher/z2_eq_bm4/blob/fd800eccc0d345f9d23dddbe86781d92c0de86b0/Z2BM4/Source/IntrinsicExpose.lean#L58-L96
