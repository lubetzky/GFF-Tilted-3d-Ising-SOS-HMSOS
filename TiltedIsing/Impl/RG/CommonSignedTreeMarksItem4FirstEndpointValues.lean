-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstEndpointBirth
import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressPrefix

/-! # Canonical endpoint birth values at shell zero -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The actual initial endpoint marks have one summable pretrim envelope
over the outer ball and all unit directions from the full endpoint space.
The prepared zero kinetic address and both initial endpoint components
are retained. -/
theorem Item4Pencil.firstEndpointBirth_pretrimEnvelope_of_endpointBudget
    {D : KernelChart} (κ : {x : ℝ // 0 < x}) (b B c₁ cΓ : ℝ)
    (hb : 0 < b) (hB : 1 ≤ B) (hbB : b < B) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hSelf : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5)
    (hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
      0 ≤ δ → 0 ≤ r → 0 ≤ P.activity →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      let E := Item4EndpointCoordinates D.p Q J
      let s := infraredScale D.shell 0
      let g (x : E) :=
        let a := x.pencil P.activity P.relativeActivity P.ratio
        D.item4Pair P.history (P.history + a.history) P.covarianceDirection a.1.covariance
      let e (n : ℕ) := C * (δ + P.activity * (r + 2)) * (b / B) ^ (n + 2)
      (c₁ / cΓ) * (5 * ∑' n, e n) ≤ 1 →
      (∀ x ∈ ball (0 : E) r, Nonempty
        (JetKernelTreeShellControl (g x 0) (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
      ∃ w : Item4SeedIx D.loc 0 .endpoint → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
        ∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
          (wickJoinedReweight ((P.seed x v 0 .endpoint).term i) κ.val s).pretrimNorm κ.val b s ≤
            ENNReal.ofReal (w i) := by
  obtain ⟨C, hC, hdeg⟩ := Item4Pencil.firstInput_degreeEnvelope_of_endpointBudget
    (D := D) κ b B hb.le hB hbB
  refine ⟨C, hC, ?_⟩
  intro J Q P δ r hδ hr hP hκ hρ hQ hV hzero E s g e hsmall hG
  let P₀ : Item4Pencil D := { P with V := JetKernel.zero D.p }
  have hV₀ : wickJoinedNormAt P₀.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal 0 := by
    exact (by
      rw [wickJoinedNormAt, ENNReal.ofReal_zero]
      apply le_of_eq
      simp only [P₀, JetKernel.zero, enorm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero, mul_zero])
  obtain ⟨he, hOrd⟩ := hdeg (J := J) P δ (r + 2) hδ (by linarith) hP hκ hρ hQ hV hzero
  obtain ⟨_, hDir⟩ := hdeg (J := J) P₀ δ (r + 2) hδ (by linarith) hP hκ hρ hQ
    (hV₀.trans (ENNReal.ofReal_le_ofReal hδ)) hzero
  let U := { y : E × E | y.1 ∈ ball (0 : E) r ∧ ‖y.2‖ ≤ 1 }
  let A (x : E) := x.pencil P.activity P.relativeActivity P.ratio
  let H (x : E) : Hist 0 := fun i => (P.history + (A x).history) i.val
  let C₀ (x : E) := D.rootInput (H x) (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
  let B₀ (v : E) := D.initialRoots (v.endpoint.smul (P.activity : ℂ))
  let K (a : (Unit ⊕ Bool) ⊕ Bool) (y : E × E) := Sum.elim (C₀ y.1).term (B₀ y.2).term a
  have he₀ (n : ℕ) : 0 ≤ e n := by dsimp only [e]; positivity
  have hm : (∑' _i : (Unit ⊕ Bool) ⊕ Bool, ENNReal.ofReal (∑' n, e n)) =
      ENNReal.ofReal (5 * ∑' n, e n) := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : Fintype.card ((Unit ⊕ Bool) ⊕ Bool) = 5 := by decide
    rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
    rfl
  have hInput (y : E × E) (hy : y ∈ U) (i : (Unit ⊕ Bool) ⊕ Bool) (n : ℕ) :
      item4JoinedDegreeMass (K i y) κ.val b s n ≤ ENNReal.ofReal (e n) := by
    rcases i with i | i
    · exact hOrd y.1 (ball_subset_ball (by linarith) hy.1) i n
    · have hv : y.2 ∈ ball (0 : E) (r + 2) :=
        mem_ball_zero_iff.mpr (hy.2.trans_lt (by linarith))
      have hz : KernelChart.z (H y.2) = 0 := by
        change (P.history 0).2 + 0 = 0
        rw [hzero, add_zero]
      have heq : P₀.V.add (y.2.endpoint.smul (P₀.activity : ℂ)) =
          y.2.endpoint.smul (P.activity : ℂ) := by
        apply JetKernel.ext_value
        funext n a z
        simp only [P₀, JetKernel.add, JetKernel.zero, zero_add]
      have hh := hDir y.2 hv
      change ∀ a n, item4JoinedDegreeMass
        ((D.rootInput (H y.2) (D.initialRoots
          (P₀.V.add (y.2.endpoint.smul (P₀.activity : ℂ))))).term a) κ.val b s n ≤ _ at hh
      rw [heq, D.rootInput_zero_eq_insert (H y.2) hz] at hh
      exact hh (.inr i) n
  obtain ⟨w, hw₀, hw, hVal⟩ := item4_firstEndpointBirthEnvelope_of_degreeEnvelope U K
    (fun y => g y.1 0) hb (div_pos D.shell.dStar.property (by positivity)) κ.property.le hc₁ hcΓ
    hSelf hBranch (fun y hy => hG y.1 hy.1) (fun _ => e) (fun _ => he₀) (fun _ => he)
    (5 * ∑' n, e n) (mul_nonneg (by norm_num) (tsum_nonneg he₀)) hsmall hm.le hInput
  refine ⟨w, hw₀, hw, ?_⟩
  intro x hx v hv i
  exact hVal (x, v) ⟨hx, hv⟩ i

end TiltedIsing.Impl.RG.Packet3
