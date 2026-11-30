# One-seed greedy blocks for the shifted Bernoulli product

### 1. Eight-point blocks and the third-insertion test

The antipodal-pair argument works when the completed part of the prefix has a period group and the partial block can follow a greedy path within that group. Here the third point selects an orientation and the first eight points give the period group. There is always a continuation by cosets of that group. The rational certificates in §4 verify that every tie choice gives those cosets through 4096 points.

Let
\[
 H_q=\{(j/q,g_qj/q)\bmod 1:0\le j<q\},\qquad (g_2,g_4,g_8)=(1,1,5).
\]
After possibly reflecting the second coordinate, the first eight points form \(H=H_8\). A block with leader \(z\) can use the following order relative to \(z\):
\[
 0,\ d,\ c,\ c+d,\ a',\ a'+d,\ a'+c',\ a'+c'+d,
 \qquad
 \begin{cases}
 d=(1/2,1/2),\\
 c,c'\in\{(1/4,1/4),(3/4,3/4)\},\\
 a'\in a+H_4,\quad a=(1/8,5/8).
 \end{cases} \tag{1}
\]
The leader of a new block can be any minimizer of the potential of the completed blocks. In the first block, \(z=0\) and the orientation makes the third point one of the two displayed values of \(c\).

#### Small subgroup minima

Use the uncentered potential \(U_S(z)=\sum_{p\in S}f(z_1-p_1)f(z_2-p_2)\). The single-point potential has its unique minimum at \(d\) because \(f(t)=1/4+(\{t\}-1/2)^2\ge1/4\) with equality only at \(t=1/2\bmod1\). Thus the second point is \(d\).

For \(S=H_q\), translate any coordinate cell of width \(1/q\) by \(H_q\) so its first coordinate is in \([0,1/q]\). Index the rows by \(j=0,\dots,q-1\), with centers \((1/(2q),(2j+1)/(2q))=(x_0,y_0)\). Put \(u_i=\{x_0-i/q\}-1/2\) and \(v_i=\{y_0-g_qi/q\}-1/2\). Both lists are permutations of \(((2i+1-q)/(2q))_{i=0}^{q-1}\), so their sums vanish. Expanding in displacements \(s,t\) from the center yields
\[
 U_{H_q}=F+G_1s+G_2t+A(s^2+t^2)+Cst+qs^2t^2,
 \quad
 \begin{cases}
 F=\sum_i(u_i^2+1/4)(v_i^2+1/4),\\
 G_1=2\sum_i u_i(v_i^2+1/4),\quad G_2=2\sum_i v_i(u_i^2+1/4),\\
 A=\sum_i(u_i^2+1/4),\quad C=4\sum_i u_iv_i .
 \end{cases} \tag{2}
\]
The two cubic coefficients vanish by the zero sums. The polynomial extends to the closed cell by continuity. The upper sign in a row applies to the first listed row index.

| \(q\) | Row \(j\) | \(F\) | \((G_1,G_2)\) | \(A\) | \(C\) |
|---:|---:|---:|---|---:|---:|
| 2 | 0, 1 | \(25/128\) | \((0,0)\) | \(5/8\) | \(\pm1/2\) |
| 4 | 0 | \(457/1024\) | \((0,0)\) | \(21/16\) | \(5/4\) |
| 4 | 1, 3 | \(441/1024\) | \((\pm1/8,\mp1/8)\) | \(21/16\) | \(-1/4\) |
| 4 | 2 | \(425/1024\) | \((0,0)\) | \(21/16\) | \(-3/4\) |
| 8 | 0, 4 | \(7241/8192\) | \((\mp1/8,\mp1/8)\) | \(85/32\) | \(5/8\) |
| 8 | 1, 3 | \(7193/8192\) | \((\mp1/32,\pm1/32)\) | \(85/32\) | \(7/8\) |
| 8 | 2, 6 | \(7209/8192\) | \((0,0)\) | \(85/32\) | \(-3/8\) |
| 8 | 5, 7 | \(7257/8192\) | \((\pm3/32,\mp3/32)\) | \(85/32\) | \(-9/8\) |

For an integer evaluation of the table use \(U_i=2((-i)\bmod q)+1-q\) and \(V_i=2((j-g_qi)\bmod q)+1-q\). Then
\[
\begin{split}
 (2q)^4 F&=\sum_i(U_i^2+q^2)(V_i^2+q^2),\\
 (2q)^3 G_1&=2\sum_i U_i(V_i^2+q^2),\qquad (2q)^3G_2=2\sum_i V_i(U_i^2+q^2),\\
 (2q)^2 A&=\sum_i(U_i^2+q^2),\qquad q^2 C=\sum_iU_i V_i .
\end{split}
\]
In each row \(B=A-|C|/2>0\). The inequalities \(2|st|\le s^2+t^2\) and \(qs^2t^2\ge0\) allow us to complete two squares:
\[
 U_{H_q}\ \ge\ F+B(s^2+t^2)+G_1s+G_2t\ \ge\ F-\frac{G_1^2+G_2^2}{4B}. \tag{3}
\]
When \(G_1=G_2=0\), equality at \(F\) requires \(s=t=0\). For \(q=2\) the full minimum set is \(M_2=\{1/4,3/4\}^2\). For \(q=4\), the lower bound for rows 1 and 3 exceeds \(425/1024\) by \(176/19456>0\), and the row 0 minimum exceeds it by \(32/1024>0\). The full minimum set is \(M_4=a+H_4\).

#### Completing a block

The third point belongs to \(M_2\). Reflection in the second coordinate preserves the kernel and fixes \(0,d\), so we can make the third point diagonal. With \(c\) the third point, \(c+d\) minimizes \(U_{H_2}\) by \(d\)-periodicity and uniquely minimizes the singleton term from \(c\). Hence the fourth point is \(c+d\). These four points give \(H_4\). The fifth point is any \(a'\in a+H_4\), and the sixth is \(a'+d\) by the same common-minimum argument. The potential now has terms from \(H_4\) and \(a'+H_2\), whose minimum sets intersect in
\[
 (a+H_4)\cap(a'+M_2)=a'+(H_4\cap M_2),
 \qquad H_4\cap M_2=\{(1/4,1/4),(3/4,3/4)\}.
\]
The seventh point comes from this intersection. The eighth is its \(d\)-translate, since the first six points are \(d\)-periodic and the singleton term is minimized uniquely there. The eight points fill \(H_4\cup(a+H_4)=H\).

For a later block let \(Q\) be the potential of the completed blocks. If they are cosets of \(H\), the potential is \(H\)-periodic. Once a leader \(z\) minimizes \(Q\), every point of \(z+H\) also minimizes it. At each stage of (1) the prescribed next point is a minimizer of the partial-block potential as well. When two functions have a common minimizer, all minimizers of their sum minimize both. This proves that (1) gives an infinite continuation.

The only possible departure within a block is an off-diagonal midpoint at the third insertion. If the third insertion is diagonal, the unrestricted partial-block minima in all remaining stages lie in \(z+H\), by the first-block calculation. Write \(T=(0,1/2)\). The off-diagonal midpoint options at the third insertion belong to \(z+T+H\) and are allowed exactly when \(Q(z+T)=Q(z)\). Thus \(Q(z+T)>Q(z)\) for every minimum \(z\) forces (1) for the entire block. Section 4 verifies this strict test for all completed block sizes below 4096 along one path and then uses symmetry to cover all tie choices to that horizon.

All singleton trajectories also have a forced antipodal-pair structure at every prefix of even length. A completed prefix of \(d\)-pairs has period \(d\). After its next minimizer \(z\) is inserted, \(z+d\) minimizes the old potential and uniquely minimizes the new term. This gives the induction without any eight-point hypothesis.

### 2. Every ninth point is irrational relative to the seed

Rows 0, 4, 2, 6, 5 and 7 of \(U_H\) have lower bounds in (3) exceeding \(7193/8192\) by \(97/38400,\ 1/512,\ 49/8576\), respectively, for the three row pairs. Rows 1 and 3 each attain \(7193/8192\) at their centers. In row 1, let \(w=s+t\), \(v=s-t\), and \(L=1/16\), the half-width of the cell. For fixed \(v\), subtract the value at \(w=0\) in (2). The difference is
\[
 w^2\left(\frac{A}{2}+\frac C4-v^2+\frac{w^2}{2}\right).
\]
Here \(|v|\le2L=1/8\) and \(A/2+C/4=99/64\). The parenthesis is at least \(99/64-1/64=49/32>0\). The permitted slice always contains \(w=0\), since \(|v|\le2L\). Thus the minimum lies on \(t=-s\). The reduced quartic is \(7193/8192-s/16+(71/16)s^2+8s^4\). Its derivative, multiplied by 16, is
\[
 p(s)=512s^3+142s-1.
\]
The derivative \(p'(s)=1536s^2+142>0\). Also \(p(1/256)=1/32768+71/128-1<0\) and \(p(1/128)\ge142/128-1>0\). Hence the unique minimizer in row 1 is at \(s=\alpha\), the unique root of \(p\) in \((1/256,1/128)\). Row 3 gives \(s=-\alpha\) by simultaneously reversing \((s,t)\). The two points have equal potential, so the full ninth-point minimum set is
\[
 \left((1/16+\alpha,3/16-\alpha)+H\right)
 \ \cup\
 \left((1/16-\alpha,7/16+\alpha)+H\right). \tag{4}
\]
These two cosets are interchanged by inversion modulo \(H\). The rational root theorem gives numerator \(\pm1\) and a power-of-two denominator for a rational root of \(p\) in lowest terms. No such root lies in the open isolating interval. Both coordinates in (4) are irrational, and reflection preserves this conclusion for the other initial orientation.

A translate of a finite subgroup has torsion differences. If a point has order dividing \(M\) in \(\mathbb T^2\), both its coordinates are integer multiples of \(1/M\). The ninth point and the seed have a difference with two irrational coordinates. Consequently every prefix of length at least nine fails to be a translate of any finite subgroup, for every tie rule. This excludes rank-one lattices and a nested hierarchy of subgroups at the larger powers of two or four. It also excludes translates of ordinary dyadic Hammersley sets and any permutation of a rational-coordinate sequence with a common translation, including the usual Sobol, Niederreiter and Halton constructions. A geometric dyadic net is a box-counting property and can contain irrational coordinates. Section 4 tests that property separately.

### 3. Exact energy reduction

Define the kernel \(W\) on \(\mathbb T^2/H\) by \(W([u])=\sum_{h\in H} K(u-h)\). For completed blocks with leaders \(z_1,\dots,z_b\), grouping the sums yields \(Q(z)=\sum_{i=1}^b W([z-z_i])\). Thus leaders of an eight-point continuation follow the singleton greedy rule for \(W\) on the quotient. Let \(q_b=\min Q\), taking \(q_0=0\), and write
\[
 \mathcal W_b=\sum_{i,j\le b} W([z_i-z_j]).
\]
Each left point in a coset interacts with an entire right coset by the same value of \(W\). Therefore \(E_{8b}=8\mathcal W_b\). During the next block, each new point has potential \(q_b\) against the completed part alone. If \(e_r\) is the diagonal-inclusive energy of the first \(r\) internal points of (1), the exact identities are
\[
 E_{8b+r}=E_{8b}+2r q_b+e_r
 = (1-r/8)E_{8b}+(r/8)E_{8(b+1)}+e_r-(r/8)e_8,\qquad 0\le r\le8. \tag{5}
\]
To compute \(e_r\), use \(e_{r+1}=e_r+5/36+2p_r^0\), where \(p_r^0\) is the minimum of the centered potential of the \(r\) internal points. For \(r=1,3,5,7\) add the singleton minimum \(K(d)=-7/144\) to the preceding even-stage minimum, by the common-minimum argument. For \(r=2,4\), subtract \(r/9\) from the two minima in §1. For \(r=6\), add the two centered minima for \(H_4,H_2\). This gives the following values for all internal orders in (1).

| \(r\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(e_r\) | \(0\) | \(5/36\) | \(13/72\) | \(17/64\) | \(73/288\) | \(1537/4608\) | \(81/256\) | \(1579/4608\) | \(313/1152\) |

In particular \(0\le e_r\le 1579/4608\) and \(0\le (r/8)e_8\le313/1152<1579/4608\). The absolute value of the interpolation correction in (5) is at most \(1579/4608\). Thus an all-prefix upper bound of order \((\log(2n))^2\) for an eight-point continuation is equivalent to the corresponding upper bound at its completed blocks, or for \(\mathcal W_b\).

The two independent half shifts in both axes would give an explicit duplication formula. Applying the circle identity to \(f\) gives \(\sum_{\epsilon=0,1} f(u+\epsilon/2)=2/3+b(2u)/2\). Therefore
\[
 \sum_{\epsilon,\eta=0,1}K(u+\epsilon/2,v+\eta/2)
 =\tfrac13\bigl(b(2u)+b(2v)\bigr)+\tfrac14 b(2u)b(2v).
\]
The axis and mixed coefficients have different ratios to their original values. The subgroup of four independent half shifts also contains points with repeated projections, whereas greedy steps cannot reuse a projection. On a slice at an old coordinate the left derivative exceeds the right derivative by \(2\sum_i f(v-v_i)>0\), the sum taken over points on that coordinate. The necessary left- and right-derivative conditions for a minimum are left \(\le0\le\) right. This explains why that product duplication cannot serve as a block rule here.

### 4. The rational certificates through 4096 points

These certificates use the floating-point run to suggest a leader in each block. The verification uses integer arithmetic. The exact answer is a list of isolated roots of explicitly specified cell polynomials, followed by the rational offsets in (1). Recursively use the exact earlier roots as coefficients. The integer table gives a box of coordinate radius \(2^{-50}\) for each root. The first leader is exactly zero.

#### A unique algebraic root in each box

On any smooth cell, a contribution from a point is \((u^2+1/4)(v^2+1/4)\) with \(u,v\in[-1/2,1/2]\) affine with slope one in their respective variables. Its Hessian has diagonal \(2(v^2+1/4),2(u^2+1/4)\) and off-diagonal \(4uv\). In a complete coset of \(H\), the eight \(u\)'s are the centered eighths displaced by a common \(\theta\), \(|\theta|\le1/16\), and reordered. Their squared sum is \(21/32+8\theta^2\le11/16\). The same holds for \(v\). Thus for one coset each diagonal is at least \(4\), and the magnitude of the off-diagonal is at most \(4\sqrt{(11/16)^2}=11/4\). The inequality \(2|st|\le s^2+t^2\) shows that the Hessian quadratic form is at least \((4-11/4)(s^2+t^2)\). For \(b\) cosets, with \(n=8b\), the lower bound is \(5b/4\ge n/8\) times the identity. Every smooth cell is a rectangle in a lift, so a stationary point in the cell is its unique minimum, by integrating this Hessian bound on line segments from the stationary point.

The local verifier uses integers on a grid with denominator \(D=2^{2048}\). For each earlier leader \(i\), its two coordinate errors from its stored center are at most \(R_i/D\). The same holds for each of its eight shifts, using lifts on the circle. To suggest a new center \(p\), the verifier runs rounded Newton iteration on the uncentered polynomial with the old centers as its sources. If the guide is \(g\), it writes the displacement from \(g\) as \((X,Y)/D\) and forms the integer polynomial
\[
 \sum_i \bigl((u_i+X)^2+D^2/4\bigr)\bigl((v_i+Y)^2+D^2/4\bigr),
\]
where here \(u_i,v_i\) are the integer centered offsets at \(g\). The physical gradient at the proposed center is the pair of polynomial derivatives divided by \(D^3\). The code checks that each component has magnitude at most \(4n/D\) and that the displacement and error balls fit inside the cell used for that calculation. Each single-point Hessian has coordinate row sums of absolute values at most \(1+1=2\). Varying the position of the \(i\)-th old leader therefore changes each gradient component by at most \(16 R_i/D\), counting its eight positions. This uses a straight segment in the lift, with the no-cusp inequality checked by the same coordinate margins. Put \(S=\sum_i R_i\) and take
\[
 R=64+\lceil 32S/b\rceil.
\]
On the closed Euclidean ball of radius \(R/D\) around \(p\) the true potential is smooth by the margin check. Its gradient at \(p\) has Euclidean norm at most \(\sqrt2(4n+16S)/D\). On the boundary, the derivative in the radial unit direction is at least
\[
 \frac{(n/8)R-\sqrt2(4n+16S)}{D}
 \ \ge\ \frac{(2-\sqrt2)(32b+16S)}{D}>0.
\]
Hence a minimizer on the closed ball lies inside it. The strict Hessian bound proves uniqueness and the coordinate radius bound \(R/D\). The code checks \(R/D<2^{-50}/4\), so rounding the center to the grid of denominator \(G=2^{50}\) gives an error less than \(1/G\). It also checks that the isolated leader lies in the quotient's horizontal interior. Its coordinates are algebraic by induction. Indeed the local polynomial is \(A(y)x^2+B(y)x+C(y)\) with algebraic coefficients, and its \(x\)-second derivative is positive. Substitute \(x=-B(y)/(2A(y))\) into the other stationarity equation and clear denominators. The resulting polynomial is nonzero because the second derivative of the reduced one-variable function at the root is the positive Schur complement of the Hessian. Thus \(y\) is algebraic, and the rational expression gives algebraic \(x\).

#### Global exclusions and exact ties

Check the quotient rectangle \([0,1/8]\times[0,1]\), which has a representative of every \(H\)-orbit. The two passes of subdivision below include its edges. The C++ verifier evaluates the uncentered potential at rational corners, using the rounded old centers. It computes a factor as
\[
 \frac{1}{G}\left(\left\lfloor
 \frac{((G t\bmod G)-G/2)^2}{G}\right\rfloor+G/4\right)
\]
at an input rational difference \(t\) on its grid, and rounds the product down by less than \(1/G\). Each factor lies in \([1/4,1/2]\), has rounding error less than \(1/G\), and the exact \(f\) is 1-Lipschitz on the circle, by its derivative on each smooth interval. For one source, perturbing its two coordinates costs at most \(1/G\) in the product. Factor and product rounding costs less than \(((1/2)+(1/2)+1)/G=2/G\) in total. Thus the code's bound \(4n/G\) covers the error at a corner or at the center of the isolated root's box.

On each coordinate slice the second derivative is at most \(n\) on smooth intervals and the jumps of the first derivative are downward. Subtracting \(nt^2/2\) makes the slice concave, since its derivative is nonincreasing on each smooth interval and across each jump. On a segment of length \(s\) the original potential is at least the endpoint interpolation minus \((n/2)\lambda(1-\lambda)s^2\), where \(0\le\lambda\le1\). This loss is at most \(ns^2/8\). Applying this in both axes gives the lower bound \(\min(\text{true corner values})-ns^2/4\) on a square of side \(s\). The code subtracts the corner error and rounds the loss upwards. It discards the square only if the resulting bound strictly exceeds an upper bound obtained at a rational query point. Any other square is subdivided unless it lies wholly inside a known root cell.

The swap with negation \(R_0(x,y)=(-y,-x)\) preserves \(H\) and the kernel. A leader coset with \(x+y\in \frac14\mathbb Z\) is invariant under \(R_0\), because adding \((x+y,x+y)\in H\) to its reflected leader gives the leader again. The local verifier certifies this invariant when the nominal sum of the new coordinates is within \(2R/D\) of a quarter. The reflected exact root, after the corresponding diagonal shift in \(H\), then has each coordinate within \(3R/D\) of the nominal center. The no-cusp check places both roots in the same cell, and uniqueness gives the exact fixedness. The verifier uses \(R_0\) only as long as all previous cosets have that property. For one old coset the verifier can also apply inversion and swap. For two old cosets, the map \(z\mapsto z_2-z\) interchanges them by evenness of \(K\). It and its composition with \(R_0\) provide the additional images used at that step.

Each allowed square around a root image has half-width at most half the nominal distance from the original root center to any old projected coordinate. The radius check requires at least eight grid units of half-width, each of size \(1/G\). The rounded centers of the true root images are within \(2/G\) in each coordinate, including the inversion through the rounded second leader. The original projection margin loses less than \(1/G\) to the errors in the old points and less than \(2/G\) to rounding or transforming the root center. These bounds leave the allowed squares entirely inside the associated smooth cells, including when a lift crosses the edge of the quotient rectangle. Each such cell has the known exact root as its unique minimum. Thus when the square cover finishes, the minimum set consists exactly of the \(H\)-translates and symmetry images used in the cover. The verifier completes all 511 covers for the data provided.

The additional test in the verifier checks the rounded center translated by \(T\) against every allowed image in the quotient rectangle. A true coincidence would put the two stored images within \(3/G\) in each coordinate. The check excludes even distance \(8/G\) in both coordinates. The \(T\)-test then holds for every minimizer, since each linear part of the symmetries sends \(T\) to \(T\) modulo \(H\). For a swap this uses \((1/2,0)-T=d\bmod1\). The check passes at each completed block below 4096 points. Therefore all tied leader choices are images of the chosen leader under isometries preserving the completed set. All tied internal orders give the same completed coset by §1. Starting at the first block and composing these isometries with the initial reflection as needed proves that every completed block set through 4096 points is isometric to the corresponding certified set. The isometries are generated by translations, swaps and coordinate sign changes. The order within a block can differ. Formula (5) nonetheless gives exactly the same prefix energies for all ties through this horizon.

#### Testing translated geometric nets

For \(n=2^m\), a geometric \((0,m,2)\)-net in base two has one point in every half-open dyadic rectangle of widths \(2^{-j},2^{-(m-j)}\), for all \(0\le j\le m\). Suppose the \(n\) projected coordinates in one axis are distinct with sorted representatives \(u_i\), \(0\le i<n\). A translation with one point per width-\(1/n\) projected bin must assign point \(i\) to bin \(k+i\bmod n\) for some \(k\), by circular order. In lifts, the interval of shifts assigning those bins is the intersection of
\[
 [k/n+i/n-u_i,\ k/n+(i+1)/n-u_i)
\]
over \(i\). It is nonempty exactly when the spread of \(u_i-i/n\) is less than \(1/n\), and this test is independent of \(k\). Whenever it passes in both axes, all translations that could give nets can therefore be tested by checking the \(n^2\) pairs of cyclic rank offsets. For a split \(j\), the assigned bins of width \(1/n\) group into consecutive batches of \(2^{m-j}\) in the first axis and \(2^j\) in the second. The code tests injectivity of the resulting rectangle labels, which is equivalent to unit occupancy since there are \(n\) labels. Integer interval bounds certify the ranks and the spread comparisons. The shifted net conclusion is invariant under the isometries of completed blocks. For reflections, choose phases avoiding all bin boundaries before or after reflecting. An exact boundary phase can first be moved by a sufficiently small positive amount in each axis without changing any half-open bin assignment.

The finite results in the report use these checks. The canonical order uses \(c=c'=(1/4,1/4)\) and \(a'=a\) in every block. In the integer energy check, each product approximation differs from the exact value by less than \(4/G\). This now includes error in both points. The change in either argument is less than \(2/G\), so the error from perturbing the product of the two factors is at most \(2/G\). The factor and product rounding add less than \(2/G\). Grouping by cosets as in (5) and adding exact diagonal block energies gives an error at most \(4n^2/G\) before display rounding.

For the eight-point set \(H\) the net property also follows directly from its digits. If \(j/8\) has bits \((a,b,c)\), then \(5j/8\bmod1\) has bits \((a\mathbin{\oplus}c,b,c)\), since adding \(4j\) modulo 8 toggles the leading bit exactly when \(c=1\). The first one bit of \(x\) and first two of \(y\) determine \(a,b,c\), as do the first two of \(x\) and first one of \(y\). The three bits in either axis alone determine them as well. Hence \(H\) in this orientation is a linear digital \((0,3,2)\)-net.

An explicit net translation for the canonical 16-point set is \((1/32,7/32)\). The inequalities \(0<\alpha<1/128\) from §2 put the translated width-\(1/16\) bin labels at \((2j,3+10j)\) for \(H\), and \((2j+1,10+10j)\) for its other coset, with labels modulo 16. Grouping these labels by \((\lfloor x/2^{4-i}\rfloor,\lfloor y/2^i\rfloor)\) for \(i=0,1,2,3,4\) gives 16 distinct pairs in each case.

Certificate source and table. [Local verifier](../experiments/hd5_isolate.py) · [Global verifier](../experiments/hd5_global.cpp) · [Isolating boxes](../experiments/hd5_check4096.txt) · [Subdivision counts](../experiments/hd5_cover4096.csv) · [Integer diagnostics](../experiments/hd5_diagnostics.py)
