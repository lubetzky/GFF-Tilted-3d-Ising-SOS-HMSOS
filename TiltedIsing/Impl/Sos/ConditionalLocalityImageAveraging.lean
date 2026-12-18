-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityAnnealedEnvelope

/-! # Finite image-law averaging on the actual SOS matching carrier
Proposition 6.18 [`prop:sos-conditional-locality`]. These are linearity and order facts for the already
identified physical matching-fiber weights, not an auxiliary probability law.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open Filter
open scoped Classical
noncomputable section
local instance imageAveragingFintype (n Θ₁ Θ₂ : ℕ+) : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _

variable {n Θ₁ Θ₂ : ℕ+} (β : ℝ)

/-- Constants have their original value under the actual image law. -/
theorem sosImageExpectation_const (hβ : 0 < β) (a : ℝ) :
    sosImageExpectation β (fun _ : RootingVolumeTorusTiling n Θ₁ Θ₂ => a) = a := by
  unfold sosImageExpectation
  rw [tsum_mul_right]
  exact mul_div_cancel_left₀ a (ne_of_gt (sosInteractingWitnessPartition_pos β hβ n Θ₁ Θ₂))

/-- Linearity of the actual image expectation. -/
theorem sosImageExpectation_add (f g : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ) :
    sosImageExpectation β (fun M => f M+g M) = sosImageExpectation β f+sosImageExpectation β g := by
  simp only [sosImageExpectation,tsum_fintype,mul_add,Finset.sum_add_distrib,add_div]

/-- Pull a scalar outside the actual image expectation. -/
theorem sosImageExpectation_mul (a : ℝ) (f : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ) :
    sosImageExpectation β (fun M => a*f M) = a*sosImageExpectation β f := by
  simp only [sosImageExpectation,tsum_fintype]
  rw [show (∑ M,physicalSosMatchingPartition β M*(a*f M)) =
      a*(∑ M,physicalSosMatchingPartition β M*f M) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
  ring

/-- Monotonicity is proved from the actual nonnegative fiber partitions. -/
theorem sosImageExpectation_mono (hβ : 0 < β)
    {f g : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ} (h : ∀ M,f M ≤ g M) :
    sosImageExpectation β f ≤ sosImageExpectation β g := by
  unfold sosImageExpectation
  apply div_le_div_of_nonneg_right _ (sosInteractingWitnessPartition_pos β hβ n Θ₁ Θ₂).le
  simp only [tsum_fintype]
  exact Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (h M) (sosImageWeight_nonneg β M)

/-- Averaging any one of the proved conditional locality envelopes,
with the exact reference event evaluated on the original physical matching. -/
theorem sosImageExpectation_le_referenceEnvelope (hβ : 0 < β)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r C u : ℝ)
    {f : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ}
    (h : ∀ M,f M ≤ C*A.card*u+C*sosLocalityReferenceError β n Θ₁ Θ₂ A r M.1.subgraph.edgeSet) :
    sosImageExpectation β f ≤ C*A.card*u+C*sosImageExpectation β
      (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
        sosLocalityReferenceError β n Θ₁ Θ₂ A r M.1.subgraph.edgeSet) := by
  apply (sosImageExpectation_mono β hβ h).trans_eq
  rw [sosImageExpectation_add,sosImageExpectation_const β hβ,sosImageExpectation_mul]

/-- The right scalar form of image-law linearity. -/
theorem sosImageExpectation_mul_right (a : ℝ) (f : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ) :
    sosImageExpectation β (fun M => f M*a) = sosImageExpectation β f*a := by
  rw [show (fun M => f M*a) = (fun M => a*f M) by funext M; ring,
    sosImageExpectation_mul,mul_comm]

/-- Generic averaging of the already proved conditional reference envelope.
The source node instantiates `f` with its actual TV or absolute covariance;
the only RG-output hypothesis here is the exact interacting witness tail. -/
theorem sosLocalityAnnealed_of_referenceEnvelope
    (hTail : SosInteractingWitnessTailStatement) (C₀ c₀ : ℝ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
        ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : NNReal)
          (T : ℝ) (f : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ), 0 ≤ T →
        (∀ M,f M ≤ (C₀*A.card*Real.exp (-c₀*β^(3/10:ℝ)*r) +
          C₀*sosLocalityReferenceError β n Θ₁ Θ₂ A r M.1.subgraph.edgeSet)*T) →
        sosImageExpectation β f ≤
          C*A.card*(Real.exp (-c*β^(3/10:ℝ)*r)+Real.exp (-c*historyRadius β*r))*T := by
  have hRef := sosConditionalLocality_annealedReference_of_interactingWitnessTail hTail
  intro K hK
  obtain ⟨D,d,β₀,hD,hd,hRefK⟩ := hRef K hK
  refine ⟨C₀*(D+1),min c₀ d,max β₀ 1,by positivity,lt_min hc₀ hd,?_⟩
  intro β hβ
  have hβlarge : β₀ ≤ β := (le_max_left β₀ 1).trans hβ
  have hβpos : 0 < β := lt_of_lt_of_le (by norm_num) ((le_max_right β₀ 1).trans hβ)
  obtain ⟨N,hN⟩ := hRefK β hβlarge
  refine ⟨N,?_⟩
  intro n Θ₁ Θ₂ hn hslope A r T f hT hpoint
  have hupper := sosImageExpectation_mono β hβpos hpoint
  rw [sosImageExpectation_mul_right,sosImageExpectation_add,
    sosImageExpectation_const β hβpos,sosImageExpectation_mul] at hupper
  apply hupper.trans
  apply mul_le_mul_of_nonneg_right _ hT
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  have hp : 0 ≤ β^(3/10:ℝ) := Real.rpow_nonneg hβpos.le _
  have hu : Real.exp (-c₀*β^(3/10:ℝ)*(r:ℝ)) ≤
      Real.exp (-(min c₀ d)*β^(3/10:ℝ)*r) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left c₀ d) hp) r.coe_nonneg
    nlinarith only [hh]
  have hv : Real.exp (-d*historyRadius β*(r:ℝ)) ≤
      Real.exp (-(min c₀ d)*historyRadius β*r) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right c₀ d) hR) r.coe_nonneg
    nlinarith only [hh]
  have hC₁ : C₀ ≤ C₀*(D+1) := by nlinarith
  have hC₂ : C₀*D ≤ C₀*(D+1) := by nlinarith
  calc
    _ ≤ C₀*A.card*Real.exp (-c₀*β^(3/10:ℝ)*r) +
        C₀*(D*A.card*Real.exp (-d*historyRadius β*r)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hN n Θ₁ Θ₂ hn hslope A r) hC₀.le)
    _ ≤ C₀*A.card*Real.exp (-(min c₀ d)*β^(3/10:ℝ)*r) +
        C₀*(D*A.card*Real.exp (-(min c₀ d)*historyRadius β*r)) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (mul_nonneg hC₀.le (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (mul_nonneg hD.le (Nat.cast_nonneg _))) hC₀.le)
    _ = C₀*((A.card:ℝ)*Real.exp (-(min c₀ d)*β^(3/10:ℝ)*r)) +
        (C₀*D)*((A.card:ℝ)*Real.exp (-(min c₀ d)*historyRadius β*r)) := by ring
    _ ≤ (C₀*(D+1))*((A.card:ℝ)*Real.exp (-(min c₀ d)*β^(3/10:ℝ)*r)) +
        (C₀*(D+1))*((A.card:ℝ)*Real.exp (-(min c₀ d)*historyRadius β*r)) :=
      add_le_add (mul_le_mul_of_nonneg_right hC₁ (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)))
        (mul_le_mul_of_nonneg_right hC₂ (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)))
    _ = _ := by ring

end
end TiltedIsing.Impl.Sos
end
