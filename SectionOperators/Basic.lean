import Mathlib.Tactic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace SectionOperators
open Matrix

/-! ## Section Operator Definition and Semigroup Law

The section operator Φ_{b,c} extracts the subsequence of coefficients
at indices congruent to c mod b.  At the sequence level this is simply
reindexing: (Φ_{b,c} f)(k) = f(b·k + c).
-/

def Phi (b c : ℕ) (f : ℕ → ℚ) : ℕ → ℚ := fun k => f (b * k + c)

theorem Phi_comp (b b' c c' : ℕ) (f : ℕ → ℚ) :
    Phi b c (Phi b' c' f) = Phi (b * b') (b' * c + c') f := by
  ext k; simp only [Phi]; congr 1; ring

theorem Phi_id (f : ℕ → ℚ) : Phi 1 0 f = f := by
  ext k; simp [Phi]

/-! ## The Key Scaling Identity

When b ≡ 1 (mod m) and c = (b−1)/m, the affine reindexing
k ↦ b·k + c transforms the statistic m·k+1 multiplicatively:
  m·(b·k + c) + 1 = b·(m·k + 1).
This is the arithmetic engine of the entire paper.
-/

theorem scaling_arith (m b k : ℕ) (hm : 0 < m) (hb : m ∣ (b - 1)) (hb2 : 1 ≤ b) :
    m * (b * k + (b - 1) / m) + 1 = b * (m * k + 1) := by
  obtain ⟨d, hd⟩ := hb
  have hbd : b = m * d + 1 := by omega
  have hdiv : (b - 1) / m = d := by rw [hd]; exact Nat.mul_div_cancel_left d hm
  rw [hdiv, hbd]; ring

/-! ## Eigenvalue Property

The sequence k ↦ (m·k+1)^r is an eigensequence of Φ_{b,c}
with eigenvalue b^r. This is an immediate consequence of the
scaling identity.
-/

theorem eigenvalue_seq (m b r : ℕ) (hm : 0 < m) (hb : m ∣ (b - 1)) (hb2 : 1 ≤ b) :
    Phi b ((b - 1) / m) (fun k => (↑(m * k + 1) : ℚ) ^ r) =
    fun k => (↑b : ℚ) ^ r * (↑(m * k + 1) : ℚ) ^ r := by
  ext k; simp only [Phi]
  rw [scaling_arith m b k hm hb hb2, Nat.cast_mul, mul_pow]

/-! ## Congruence Arithmetic and K-Semigroup

If b ≡ b' ≡ 1 (mod m) then b·b' ≡ 1 (mod m) and the
residues compose correctly: b'·c + c' = c'', where
c = (b−1)/m, c' = (b'−1)/m, c'' = (bb'−1)/m.
This yields the semigroup law K_{b,m,n} · K_{b',m,n} = K_{bb',m,n}.
-/

theorem dvd_mul_sub_one {m b b' : ℕ} (hb : m ∣ (b - 1)) (hb' : m ∣ (b' - 1))
    (hb2 : 1 ≤ b) (hb2' : 1 ≤ b') : m ∣ (b * b' - 1) := by
  obtain ⟨d, hd⟩ := hb; obtain ⟨d', hd'⟩ := hb'
  have hbd : b = m * d + 1 := by omega
  have hbd' : b' = m * d' + 1 := by omega
  subst hbd; subst hbd'
  exact ⟨m * d * d' + d + d', by
    have := (show (m*d+1)*(m*d'+1) = m*(m*d*d'+d+d')+1 from by ring); omega⟩

theorem residue_comp (m b b' : ℕ) (hm : 0 < m) (hb : m ∣ (b - 1)) (hb' : m ∣ (b' - 1))
    (hb2 : 1 ≤ b) (hb2' : 1 ≤ b') :
    b' * ((b - 1) / m) + (b' - 1) / m = (b * b' - 1) / m := by
  obtain ⟨d, hd⟩ := hb; obtain ⟨d', hd'⟩ := hb'
  have hbd : b = m * d + 1 := by omega
  have hbd' : b' = m * d' + 1 := by omega
  subst hbd; subst hbd'
  simp only [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hm]
  rw [show (m*d+1)*(m*d'+1)-1 = m*(m*d*d'+d+d') from by
    have := (show (m*d+1)*(m*d'+1) = m*(m*d*d'+d+d')+1 from by ring); omega,
    Nat.mul_div_cancel_left _ hm]; ring

theorem K_semigroup_comp (m b b' : ℕ) (hm : 0 < m)
    (hb : m ∣ (b - 1)) (hb' : m ∣ (b' - 1)) (hb2 : 1 ≤ b) (hb2' : 1 ≤ b')
    (f : ℕ → ℚ) :
    Phi b ((b - 1) / m) (Phi b' ((b' - 1) / m) f) =
    Phi (b * b') ((b * b' - 1) / m) f := by
  rw [Phi_comp, residue_comp m b b' hm hb hb' hb2 hb2']

/-! ## Vandermonde Argument and Linear Independence

The eigenvectors k ↦ (m·k+1)^j for j = 0,…,n are linearly
independent as functions ℕ → ℚ. The proof evaluates them at
k = 0,…,n to obtain a Vandermonde matrix with distinct nodes
1, m+1, 2m+1, …, mn+1, whose determinant is nonzero.
-/

def nodes (m : ℕ) (n : ℕ) : Fin (n + 1) → ℚ :=
  fun i => (↑(m * (i : ℕ) + 1) : ℚ)

theorem vandermonde_det_ne_zero (m n : ℕ) (hm : 0 < m) :
    (vandermonde (nodes m n)).det ≠ 0 := by
  rw [det_vandermonde]
  apply ne_of_gt
  apply Finset.prod_pos; intro i _
  apply Finset.prod_pos; intro j hj
  rw [Finset.mem_Ioi] at hj
  change 0 < nodes m n j - nodes m n i
  unfold nodes; rw [sub_pos]; apply Nat.cast_lt (α := ℚ) |>.mpr
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hj hm) 1

theorem vandermonde_isUnit (m n : ℕ) (hm : 0 < m) :
    IsUnit (vandermonde (nodes m n)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (vandermonde_det_ne_zero m n hm))

theorem eigenvectors_linearIndependent (m n : ℕ) (hm : 0 < m) :
    LinearIndependent ℚ
      (fun j : Fin (n + 1) => fun k : ℕ => ((m * k + 1 : ℕ) : ℚ) ^ (j : ℕ)) := by
  apply LinearIndependent.of_comp
    (LinearMap.funLeft ℚ ℚ (Fin.val : Fin (n + 1) → ℕ))
  change LinearIndependent ℚ (fun j : Fin (n + 1) =>
    (LinearMap.funLeft ℚ ℚ Fin.val) (fun k : ℕ => ((m * k + 1 : ℕ) : ℚ) ^ (j : ℕ)))
  suffices h : (fun j : Fin (n+1) => (LinearMap.funLeft ℚ ℚ Fin.val)
    (fun k : ℕ => ((m*k+1 : ℕ) : ℚ)^(j : ℕ))) = (vandermonde (nodes m n)).col by
    rw [h]; exact Matrix.linearIndependent_cols_of_isUnit (vandermonde_isUnit m n hm)
  ext j i; simp [LinearMap.funLeft, vandermonde, nodes]

/-! ## Main Theorems

Theorem 4.1 (Eigenbasis): For m ≥ 1, b ≥ 2 with m ∣ (b−1),
the section operator Φ_{b,(b−1)/m} restricted to polynomial
sequences of degree ≤ n has eigenvectors
  e_j(k) = (m·k+1)^j,  j = 0,…,n
with eigenvalues b^j.  These eigenvectors are linearly independent
(hence form a basis of the (n+1)-dimensional space of polynomial
sequences of degree ≤ n).

Corollary (Spectral expansion): Any linear combination
f = Σ_j c_j · e_j satisfies Φ_{b,c}(f) = Σ_j b^j · c_j · e_j.

Proposition 4.2 (K-semigroup): Φ_{b,c} ∘ Φ_{b',c'} = Φ_{bb',c''}
on all sequences, where c'' = (bb'−1)/m.
-/

theorem main_eigenbasis (m b n : ℕ) (hm : 0 < m) (hb : m ∣ (b - 1)) (hb2 : 2 ≤ b)
    (j : Fin (n + 1)) :
    Phi b ((b - 1) / m)
      (fun k => ((m * k + 1 : ℕ) : ℚ) ^ (j : ℕ)) =
    fun k => (b : ℚ) ^ (j : ℕ) * ((m * k + 1 : ℕ) : ℚ) ^ (j : ℕ) :=
  eigenvalue_seq m b j hm hb (by omega)

theorem spectral_expansion (m b n : ℕ) (hm : 0 < m) (hb : m ∣ (b - 1)) (hb2 : 2 ≤ b)
    (coeffs : Fin (n + 1) → ℚ) :
    Phi b ((b - 1) / m)
      (fun k => ∑ j : Fin (n + 1), coeffs j * ((m * k + 1 : ℕ) : ℚ) ^ (j : ℕ)) =
    fun k => ∑ j : Fin (n + 1),
      (b : ℚ) ^ (j : ℕ) * coeffs j * ((m * k + 1 : ℕ) : ℚ) ^ (j : ℕ) := by
  ext k; simp only [Phi]
  simp_rw [scaling_arith m b k hm hb (by omega), Nat.cast_mul, mul_pow]
  congr 1; ext j; ring

end SectionOperators
