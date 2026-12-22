import Target

open Matrix
open scoped ComplexOrder BigOperators
noncomputable section
namespace WhiteRegion

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

def herm (a x y z : ℝ) : Q :=
  !![(a+z:ℝ), (x:ℂ)-(y:ℂ)*Complex.I;
     (x:ℂ)+(y:ℂ)*Complex.I, (a-z:ℝ)]

def coord (M : Q) : ℝ × ℝ × ℝ × ℝ :=
  (((M 0 0).re+(M 1 1).re)/2, (M 0 1).re, -(M 0 1).im, ((M 0 0).re-(M 1 1).re)/2)

lemma herm_isHermitian (a x y z : ℝ) : (herm a x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [herm,Matrix.conjTranspose_apply,Complex.mul_re,Complex.mul_im]

lemma trace_herm (a x y z : ℝ) : (herm a x y z).trace=(2*a:ℝ) := by
  rw [Matrix.trace_fin_two]
  simp [herm]
  ring

lemma det_herm (a x y z : ℝ) : (herm a x y z).det=(a^2-x^2-y^2-z^2:ℝ) := by
  rw [Matrix.det_fin_two]
  simp [herm]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma herm_decompose (M : Q) (hM : M.IsHermitian) :
    herm (coord M).1 (coord M).2.1 (coord M).2.2.1 (coord M).2.2.2=M := by
  have h (i j : Fin 2) : star (M j i)=M i j := congrFun (congrFun hM i) j
  have hi0 := congrArg Complex.im (h 0 0)
  have hi1 := congrArg Complex.im (h 1 1)
  have hz0 : (M 0 0).im=0 := by simpa [Complex.star_def] using (show -(M 0 0).im=(M 0 0).im by exact hi0) |> fun hh => by linarith
  have hz1 : (M 1 1).im=0 := by simpa [Complex.star_def] using (show -(M 1 1).im=(M 1 1).im by exact hi1) |> fun hh => by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [herm,coord,← h 1 0,Complex.mul_re,Complex.mul_im,hz0,hz1] <;> ring

lemma herm_psd_iff (a x y z : ℝ) : (herm a x y z).PosSemidef ↔
    0≤a ∧ x^2+y^2+z^2≤a^2 := by
  constructor
  · intro h
    have ht := Complex.nonneg_iff.mp h.trace_nonneg |>.1
    rw [trace_herm,Complex.ofReal_re] at ht
    have hd := Complex.nonneg_iff.mp h.det_nonneg |>.1
    rw [det_herm,Complex.ofReal_re] at hd
    constructor <;> linarith
  · rintro ⟨ha,h⟩
    let H := herm_isHermitian a x y z
    let ev := H.eigenvalues
    have ht := H.trace_eq_sum_eigenvalues
    have hd := H.det_eq_prod_eigenvalues
    rw [trace_herm,Fin.sum_univ_two] at ht
    rw [det_herm,Fin.prod_univ_two] at hd
    have ht' : 2*a=ev 0+ev 1 := by simpa [ev] using congrArg Complex.re ht
    have hd' : a^2-x^2-y^2-z^2=ev 0*ev 1 := by simpa [ev,Complex.mul_re,pow_two] using congrArg Complex.re hd
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
    change ∀ i,0≤ev i
    intro i
    have hp : 0≤ev 0*ev 1 := by linarith
    fin_cases i
    · change 0≤ev 0
      by_contra! hneg
      have hpos : 0<ev 1 := by linarith
      exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hneg hpos)
    · change 0≤ev 1
      by_contra! hneg
      have hpos : 0<ev 0 := by linarith
      exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hpos hneg)

lemma herm_add (a x y z b u v w : ℝ) :
    herm a x y z + herm b u v w = herm (a+b) (x+u) (y+v) (z+w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm] <;> ring

lemma herm_trace_mul (a x y z b u v w : ℝ) :
    Matrix.trace (herm a x y z * herm b u v w)=(2*(a*b+x*u+y*v+z*w):ℝ) := by
  rw [Matrix.trace_fin_two]
  simp [Matrix.mul_apply,Fin.sum_univ_two,herm]
  linear_combination (norm:=ring) (-2*(y:ℂ)*(v:ℂ))*Complex.I_sq

end WhiteRegion
