# A weighted four-site certificate

## Statement

For $L\ge9$, let $H=H_0$ be the sum of the spin-4 projectors on the cyclic bonds of $L$ spin-2 sites. We prove

$$
\ker H\ne\{0\},\qquad H^2\succeq \frac{3}{16}H,\qquad
\operatorname{spec}(H)\subseteq\{0\}\cup\{x\in\mathbb R:x\ge3/16\}.
$$

Both $e_0=0$ and $e_1=\min\{\lambda\in\operatorname{spec}(H):\lambda>0\}$ are attained by nonzero eigenvectors, with $3/16\le e_1-e_0\le L$. The proof uses all magnetic sectors. No uniqueness of the ground state is required.

## Coordinates

At each site the index $r\in\{0,1,2,3,4\}$ represents magnetic number $2-r$. Use orthogonal basis vectors with squared norms $w_r=\binom4r$. For a configuration $x$ put $D_x=\prod_i w_{x_i}$ and use the Hermitian form $\langle f,g\rangle=\sum_x D_x\overline{f(x)}g(x)$. Every weight is positive.

The bond matrix at output $(r,s)$ and input $(u,v)$ is

$$
P_{rs,uv}=\mathbf1_{r+s=u+v}\frac{w_u w_v}{\binom8{r+s}}.
$$

The rows sum to one and depend only on $r+s$, so $P^2=P$. Weighted detailed balance gives $P^*=P$. For the pair Casimir $C$, the diagonal is $12+2(2-r)(2-s)$ and the coefficients of inputs $(r+1,s-1)$ and $(r-1,s+1)$ are $(4-r)s$ and $r(4-s)$. Boundary coefficients vanish. `casimir_projector` checks the polynomial identity

$$
P=\frac{(C-12)(C-6)(C-2)C}{8\cdot14\cdot18\cdot20}.
$$

This selects total spin four. The exchange in `path` is $(C-12)/2$. Splitting the configuration into a bond and its complement transports the adjoint and projection identities to the whole ring. Disjoint bonds commute, giving $\langle P_i f,P_j f\rangle=\|P_iP_j f\|^2$ for those pairs.

## Zero energy

For cyclic edge bits $b_i$ define $x_i(b)=b_{i-1}+1-b_i$. With $e_x$ the coordinate delta function, set

$$
g=\sum_b(-1)^{\sum_i b_i}\frac{e_{x(b)}}{D_{x(b)}}.
$$

Flipping $b_i$ preserves the outside configuration and the sum of the two indices on bond $i$. The input weights in $P_i$ cancel the corresponding factors in the denominator. Thus the two projected terms have equal magnitude and opposite sign. Every $P_i$ kills $g$. For the pattern with only $b_0=1$, the value $x_1=2$ forces $b_0=1$ and $b_1=0$. Successive differences then fix every bit. The corresponding coefficient cannot cancel, so $g\ne0$.

## Four sites

Write $A=P_0+P_1+P_2$ on an open four-site interval. The certificate is

$$
8A^2-5A+4P_1\succeq0.
$$

Partition the 625 configurations by the sum of their indices. On each of the 17 blocks let $K=280A$, $B=280P_1$ and $D=\operatorname{diag}(D_x)$. The denominators $\binom8q$ divide 280. The integer matrix checked on this block is

$$
M=D(K^2-175K+140B)=9800D(8A^2-5A+4P_1).
$$

`action` and `middle_action` identify the coordinate sums, and `row_action` composes them. Real and imaginary parts contribute separate real quadratic forms because the matrix is real symmetric.

For a leading pivot $p$, off-diagonal column $c$, trailing matrix $T$ and previous positive divisor $d$ (initially one), check symmetry and discard a zero pivot only with a zero row. Otherwise require $p>0$ and compute $N=(pT-cc^\mathsf{T})/d$, checking exact division. For a scalar $a$ and tail $z$,

$$
p\,(a,z)^\mathsf{T}M(a,z)=(pa+c^\mathsf{T}z)^2+d\,z^\mathsf{T}Nz.
$$

This proves positivity by induction. The natural-number calculation stores each entry with bias $2^{32}d$. It checks initial nonnegativity, the pivot comparisons and the undivided identities. `decode` proves these checks imply the signed integer recurrence, including the zero-pivot branch. No rounded factors enter the proof.

## Translation and spectrum

Let $q_{ij}=\operatorname{Re}\langle P_i f,P_j f\rangle$ and $R_d=\sum_i q_{i,i+d}$. The four-site inequality expands to

$$
3q_{00}+7q_{11}+3q_{22}+16(q_{01}+q_{12}+q_{02})\ge0.
$$

On each translated window, fix the outside configuration, apply this inequality and sum with the positive outside weights. Summing all translations gives $13R_0+32R_1+16R_2\ge0$. Symmetry gives $R_{-d}=R_d$ and disjointness gives $R_d\ge0$ except possibly at $d=\pm1$. Hence

$$
16\|Hf\|^2=16\sum_d R_d\ge16R_0+32R_1+16R_2\ge3R_0.
$$

Here $R_0=\langle f,Hf\rangle$. Self-adjointness gives the square inequality. For a nonzero eigenvector the eigenvalue is real and nonnegative, and $16\lambda^2\ge3\lambda$ implies $\lambda=0$ or $\lambda\ge3/16$. The cutoff and bound are independent of parity and length.

## Attainment of the first excitation

Let $u(x)=1$ for every configuration. By `mass_sum`, each row of a bond projector sums to one, so $P_i u=u$. Thus `constant_excitation` gives $Hu=Lu$ with $u\ne0$. Since $L\ge9$, this supplies a positive eigenvalue, not a claim that $L$ is the smallest one.

In `chain_gap`, the bond sums define a complex linear endomorphism of the finite-dimensional configuration space. Its eigenvalue set is finite by `Module.End.finite_hasEigenvalue`. Among eigenvalues with positive real part and a nonzero eigenvector, `Set.exists_min_image` selects one with minimal real part. The spectral estimate shows that this eigenvalue is real, so its real part $e_1$ is itself attained and satisfies $e_1\ge3/16$. Every other eigenvalue is either zero or at least $e_1$. Together with the ground state, these are exactly the conditions of `GapAt` at zero. `UniformGap` allows the two energies to depend on length, while keeping the lower bound and cutoff fixed.
