# Critical-point certificates for the LINW census classes (Russell cubic)

Files: classes.py (class list, origin test), solve.py (search), posdim.py (3 slice cases), build.py (writes certs.json,
computes Q_i by exact division), verify.py + verify_output.txt (independent re-check, Fractions + flint + sympy).

Counts: 528 classes = 53 origin + 430 cert + 45 noncritical (483 critical, as the lead found).

Method
- Per class: sympy groebner (grevlex, over Q) of E0..E5 in x,y,z,t,w,c. {1} -> noncritical. Zero-dimensional -> certificate.
- Separating form s in (x, y, z, t first; then w, c and small sums if needed): lex GB of E + (s - form), eliminating down to a
  univariate f(s); factor over Q, take the smallest-degree irreducible factor P (ties: smaller coefficient height). When f is
  squarefree the lex basis has shape x = X(s), ...; reduced mod P. Otherwise (nonreduced component, e.g. t^2 in the basis)
  GB of E + (s - form) + P is used and a pure power v^k gives v = 0. Best (deg P, height) over forms is kept.
- Q_i = E_i(X(s),..,C(s)) / P exactly (rational coefficients, remainder asserted zero); verify.py re-does all identities.
- 3 classes have a positive-dimensional critical set (y free); certified on the slice y = 0 (recorded as "slice" in the
  record): keys ((1,0,-1,1),(0,0,1,-2)), ((1,0,0,0),(0,0,1,-1)), ((0,0,1,-1),(1,0,0,1)). These are P of degree 1, 1, 1.
- Origin classes: w0 = -l0_j/l1_j (any j in y,z,t with l1_j != 0). If l1 = (+-1,0,0,0) and l0 has zero y,z,t, any w0
  works; w0 = 0 is recorded. c = l0x + w0*l1x.
- No certificates are claimed to be of minimum possible degree beyond the following: the degree of P is the degree of the
  chosen closed point; the smallest factor over the tried forms is used.

Degree distribution of P (deg: classes): 1:28, 2:38, 3:19, 4:27, 5:46, 6:26, 7:4, 8:66, 9:41, 10:135.
No class resisted. The maximal degree is 10 (dimension of the quotient algebra is at most 10 for zero-dim classes).
Largest coefficient of any P is 58211. Only the l0=l1=(-1,0,0,0) class has an arbitrary w0 (0 recorded).

Timings (2 cores shared): grevlex scan of all classes 41 s; certificate search about 12 min with two processes; build
a few seconds; verify.py about 2 s. First attempt with every candidate form tried was too slow (up to 50 s per class);
candidate forms were then limited and each lex GB given a 4 s alarm.
