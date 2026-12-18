-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteCutoffDecomposition
import TiltedIsing.Impl.RG.SmoothSourceCumulants
import Mathlib.Tactic

/-! # Tested majorant from finite-period bounds -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

variable {D : AdaptedInfraredCutoffData} {u : ℝ}

/-- Sum the tested shell norms up to the observation scale using geometric growth
with exponent m - 2 - 1/128 in the shell index. -/
theorem packet9_sumBelowObservation_of_shellBounds (D : AdaptedInfraredCutoffData) (m : ℕ) (hm : 3 ≤ m)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, C ≤ B ∧ ∀ K : ℝ, 0 < K → ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J →
      ∀ Δ : ℕ → ℂ, (∀ j < J, ‖Δ j‖ ≤ C * (K * infraredScale D.shell j) ^ (2 - (m:ℝ)) *
        (2:ℝ) ^ (-(1/128:ℝ) * j)) →
      ∑ j ∈ Finset.range J, ‖Δ j‖ ≤ B * K ^ (-(1/128:ℝ)) := by
  let d := D.shell.dStar.val
  let a := (m:ℝ) - 2
  let b : ℝ := 1/128
  let r := (2:ℝ) ^ (a-b)
  let A := C * r / (r-1)
  have hd : 0 < d := D.shell.dStar.property
  have ha : b < a := by
    unfold b a
    linarith [show (3:ℝ) ≤ m by exact_mod_cast hm]
  refine ⟨max C (A * d^(-b)), le_max_left _ _, ?_⟩
  intro K hK J hJ Δ hΔ
  have hkj : (2:ℝ)^J ≤ 2 * (K*d) := by
    rw [infraredScale, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at hJ
    exact hJ.trans (by change K*d ≤ 2*(K*d); linarith [mul_pos hK hd])
  have he (j : ℕ) (hj : j < J) :
      ‖(‖Δ j‖ : ℂ)‖ ≤ C * (K*d)^(-a) * ((2:ℝ)^(a-b))^j := by
    rw [Complex.norm_of_nonneg (norm_nonneg _)]
    refine (hΔ j hj).trans (le_of_eq ?_)
    have h2 : (0:ℝ) < 2 := by norm_num
    rw [infraredScale, ← mul_div_assoc, show 2 - (m:ℝ) = -a by unfold a; ring,
      Real.div_rpow (mul_pos hK hd).le (pow_pos h2 j).le,
      ← Real.rpow_natCast_mul h2.le j (-a), ← Real.rpow_mul_natCast h2.le (a-b) j,
      div_eq_mul_inv _ ((2:ℝ) ^ ((j:ℝ) * -a)), ← Real.rpow_neg h2.le,
      mul_assoc C, mul_assoc, ← Real.rpow_add h2]
    unfold b d
    ring_nf
  have hl := smoothSourceBelowObservation_of_shellBound J (mul_pos hK hd) hkj ha hC
    (fun j => (‖Δ j‖ : ℂ)) he
  rw [← Complex.ofReal_sum, Complex.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _),
    Real.mul_rpow hK.le hd.le] at hl
  refine hl.trans ?_
  change A * (K^(-b) * d^(-b)) ≤ max C (A * d^(-b)) * K^(-b)
  rw [mul_comm (K^(-b)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Pass the eventual finite-period bounds from the proof of Proposition 5.56 [`prop:smooth-source-cumulants`] to the plane
using the reference telescope, and sum the tested norms below the observation scale. -/
theorem packet9TestedMajorant_of_periodBounds
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {W : GMT20WardTorusParameters} {χ : ReferenceLatticeProfile}
    {T : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {hT : ∀ i, (T i).det ≠ 0}
    {c : Fin 3 → Bool → ℂ} {g : ℂ}
    (ha : Packet9LatticeTestedTelescope B)
    (hb : Packet9ReferenceTestedTelescope D u W χ T hT c g)
    (hw : ∀ n : ℕ, 3 ≤ n → ∀ ε R S, ∃ (k₀ : ℕ+) (C : ℝ), 0 ≤ C ∧
      ∀ a : Fin n → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₀ ≤ k →
      let K := ((k:ℕ):ℝ)
      let A := packet9LatticeProfiles a k
      let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
      let E := fun j L => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A -
        packet9ShellScalarAt D u Jp j L
      ∀ J : ℕ, 1 ≤ K * infraredScale D.shell J → K * infraredScale D.shell J < 2 →
      ‖packet9TaylorPairing (fun e => (B.sourceFunctional e).ultraviolet) A‖ ≤ C*K^(2-(n:ℝ)) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖packet9UVScalarAt D u Jp L‖ ≤ C*K^(2-(n:ℝ)) + η) ∧
      (∀ j < J, ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖E j L‖ ≤
        C * (K * infraredScale D.shell j) ^ (2-(n:ℝ)) * (2:ℝ)^(-(1/128:ℝ)*j) + η) ∧
      ∀ l : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ‖E (J+l) L‖ ≤
        C * (2:ℝ)^(-(1/128:ℝ)*J) * (2:ℝ)^(-(l:ℝ)/4) + η) :
    Packet9TestedMajorant B D u c := by
  intro n hn ε R S
  obtain ⟨k₁,hb'⟩ := hb n hn ε R S
  obtain ⟨k₀,C,hC,hw'⟩ := hw n hn ε R S
  obtain ⟨C',hC',hsum⟩ := packet9_sumBelowObservation_of_shellBounds D n hn C hC
  refine ⟨max k₀ k₁,C',hC.trans hC',?_⟩
  intro a h k hk J hJ hJ'
  obtain ⟨hk₀,hk₁⟩ := max_le_iff.mp hk
  obtain ⟨hu,hl,_⟩ := ha.2 n hn ε R S a h k
  obtain ⟨_,_,_,hv,hs,_⟩ := hb' a h k hk₁
  obtain ⟨hU,hV,hlo,hhi⟩ := hw' a h k hk₀ J hJ hJ'
  let K := ((k:ℕ):ℝ)
  let A := packet9LatticeProfiles a k
  let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
  let X j := packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
  let Δ j := X j - packet9PlaneShell D u Jp j
  have hK : 0 < K := by
    unfold K
    exact_mod_cast k.pos
  have low (j : ℕ) (hj : j < J) : ‖Δ j‖ ≤ C * (K * infraredScale D.shell j) ^
      (2-(n:ℝ)) * (2:ℝ)^(-(1/128:ℝ)*j) := by
    apply le_of_forall_pos_le_add
    intro η hη
    exact le_of_tendsto ((hs j).const_sub (X j)).norm (hlo j hj η hη)
  refine ⟨hu,hl,hU.trans (mul_le_mul_of_nonneg_right hC' (by positivity)),?_,?_,
    hsum K hK J hJ Δ low,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hC' (by positivity))
    exact le_of_forall_pos_le_add fun η hη => le_of_tendsto hv.norm (hV η hη)
  · intro j hj
    have hp : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    exact (low j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
  · intro l
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
    exact le_of_forall_pos_le_add fun η hη =>
      le_of_tendsto ((hs (J+l)).const_sub (X (J+l))).norm (hhi l η hη)

end TiltedIsing.Impl.RG.Weak51
end
