-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilCarry
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilCoordinates

import Mathlib.Tactic

/-! # Differentiable primitive paths through successive fixed trims -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem map_insert {p : Fin 2 → ℝ × ℝ} (R : KernelRoots p)
    (K : JetKernel p) (f : JetKernel p → JetKernel p) :
    (R.insert K).map f = (R.map f).insert (f K) := by
  change KernelRoots.mk (Unit ⊕ R.Ix) (f ∘ Sum.elim (fun _ => K) R.term) _ =
    KernelRoots.mk (Unit ⊕ R.Ix) (Sum.elim (fun _ => f K) (f ∘ R.term)) _
  congr 1
  funext i
  cases i <;> rfl

private theorem map_map {p : Fin 2 → ℝ × ℝ} (U : KernelRoots p)
    (f g : JetKernel p → JetKernel p) :
    (U.map f).map g = U.map (g ∘ f) := rfl

private theorem zero_rootInput (D : KernelChart) (H : Hist 0) (hz : KernelChart.z H = 0)
    (U : KernelRoots D.p) :
    D.rootInput H U = U.insert (JetKernel.zero D.p) := by
  have hkin : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    cases ht : D.loc <;>
      simp [KernelChart.kin, KernelChart.embed, ht, JetKernel.localize, JetKernel.add,
        JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, JetKernel.smul,
        JetKernel.zero]
  have hN : JetKernel.normalize (p := D.p) 1 = id := by
    funext K
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  simp only [KernelChart.rootInput, hz, add_zero, if_pos rfl, hkin, hN]
  rfl

/-- At shell zero the prepared input is the endpoint split with the
separate zero kinetic address. -/
theorem KernelChart.rootInput_zero_eq_insert (D : KernelChart) (H : Hist 0)
    (hz : KernelChart.z H = 0) (U : KernelRoots D.p) :
    D.rootInput H U = U.insert (JetKernel.zero D.p) :=
  zero_rootInput D H hz U

/-- Each term of the prescribed ordinary pencil has a weighted complex
differentiable lift at every visited scale. The ordinary root index and
initial tags are fixed throughout the pencil. A factor `R ≤ √2` is
available for the next field division, and the trim uses the same
spatial rate at each depth. See Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.pairedRootOut_hasDifferentiablePaths_of_shellControl
    (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hSh : D.shell = A.shell) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ b R : ℝ), 0 < κ → κ ≤ cap → ∀ (hb : 1 ≤ b)
      (hR : 1 ≤ R), R ≤ Real.sqrt 2 →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (u : E → ℂ) (θ : E → ℕ → ℂ)
      (J : ℕ),
      (h 0).2 = 0 →
      (∀ j ≤ J, ‖(1 + (h j).2)⁻¹‖ ≤ R) →
      Differentiable ℂ u → (∀ j ≤ J, Differentiable ℂ (fun x => θ x j)) →
      let s := infraredScale D.shell
      let H (j : ℕ) : Hist j := fun i => h i.val
      let Q (j : ℕ) : JetKernelTreeNormParameters :=
        ⟨κ, b, s j, zero_lt_one.trans_le hb, div_pos D.shell.dStar.property (by positivity)⟩
      let P (j : ℕ) : JetKernelTreeNormParameters :=
        ⟨Real.sqrt 2 * κ, b * R, s (j + 1), mul_pos (Q j).rho_pos (zero_lt_one.trans_le hR),
          (Q (j + 1)).scale_pos⟩
      V.FiniteAt κ b (s 0) → K.FiniteAt κ b (s 0) →
      (∀ j ≤ J, ∃ c₁ cΓ d : ℝ, 0 < d ∧
        Nonempty (JetKernelTreeShellControl (D.pair (H j)) κ (s j) c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl (D.preparedDirection h dg j) κ (s j)
          (d * c₁) (d * cΓ))) →
      ∀ j ≤ J, KernelRoots.HasDifferentiablePaths
        (fun x => D.pairedRootOut (V.add (K.smul (u x))) h (D.primitivePencilPair h dg (θ x)) j)
        (fun v : JetKernelTreeFullSpace D.p (P j) => v.val) := by
  obtain ⟨cap, hcap, htrim⟩ := D.fixedRem_exists_clm A hS hSh
  refine ⟨cap, hcap, ?_⟩
  intro κ b R hκ hk hb hR hR₂ E _ _ V K h dg u θ J hz hratio hu hθ s H Q P hV hK hcontrol
  letI normedInputs (j : ℕ) := instNormedAddCommGroupJetKernelFiniteInputSpace D.p (Q j)
  letI complexInputs (j : ℕ) := instNormedSpaceComplexJetKernelFiniteInputSpace D.p (Q j)
  let U (j : ℕ) (x : E) :=
    D.rootInput (H j) (D.pairedRootFull (V.add (K.smul (u x))) h (D.primitivePencilPair h dg (θ x)) j)
  let O (j : ℕ) (x : E) :=
    D.pairedRootOut (V.add (K.smul (u x))) h (D.primitivePencilPair h dg (θ x)) j
  have contract (j : ℕ) (hj : j ≤ J)
      (hU : KernelRoots.HasDifferentiablePaths (U j)
        (fun v : JetKernelFiniteInputSpace D.p (Q j) => v.val)) :
      KernelRoots.HasDifferentiablePaths (O j) (fun v : JetKernelTreeFullSpace D.p (P j) => v.val) := by
    obtain ⟨c₁, cΓ, d, hd, ⟨S⟩, ⟨T⟩⟩ := hcontrol j hj
    have hC := hU.contract_of_shellControl (Q j) S T hd R (zero_lt_one.trans_le hR)
      hR₂ (fun x => θ x j) (hθ j hj)
    change KernelRoots.HasDifferentiablePaths (O j)
      (fun v : JetKernelTreeFullSpace D.p (coefficientRgPretrimParameters
        { Q j with ρ := b * R, rho_pos := mul_pos (Q j).rho_pos (zero_lt_one.trans_le hR) }) => v.val) at hC
    have he : coefficientRgPretrimParameters
        { Q j with ρ := b * R, rho_pos := mul_pos (Q j).rho_pos (zero_lt_one.trans_le hR) } = P j := by
      simp only [P, Q, coefficientRgPretrimParameters, jetKernelHalfNormParameters, s, infraredScale_succ]
    let C (T : JetKernelTreeNormParameters) : Prop :=
      KernelRoots.HasDifferentiablePaths (O j) (F := JetKernelTreeFullSpace D.p T) Subtype.val
    exact (congrArg C he).mp hC
  intro j hj
  induction j with
  | zero =>
    have hI := D.initialRoots_hasDifferentiablePaths_of_finiteAt (Q 0) hκ rfl u hu V K hV hK
    let Z : JetKernelFiniteInputSpace D.p (Q 0) := 0
    have hZ (x : E) : U 0 x = (D.initialRoots (V.add (K.smul (u x)))).insert Z.val :=
      zero_rootInput D (H 0) hz _
    apply contract 0 hj
    rw [show U 0 = _ from funext hZ]
    exact hI.insert Z
  | succ j ih =>
    have ho := ih (Nat.le_of_succ_le hj)
    let S : JetKernelTreeNormParameters :=
      { Q (j + 1) with ρ := b * R, rho_pos := mul_pos (Q j).rho_pos (zero_lt_one.trans_le hR) }
    obtain ⟨L, hL⟩ := htrim hκ hk j (b := b * R) (one_le_mul_of_one_le_of_one_le hb hR)
    obtain ⟨N, hN⟩ := exists_continuousPencilNormalize (p := D.p) (Q (j + 1))
      (1 + (h (j + 1)).2) R hR (hratio (j + 1) hj)
    let M : JetKernelTreeFullSpace D.p (P j) →L[ℂ] JetKernelFiniteInputSpace D.p (Q (j + 1)) :=
      (show JetKernelTreeFullSpace D.p S →L[ℂ] _ from N).comp
        (show JetKernelTreeFullSpace D.p (P j) →L[ℂ] JetKernelTreeFullSpace D.p S from L)
    let z := KernelChart.z (H (j + 1))
    let f := JetKernel.normalize (p := D.p) (1 + z)
    have hM (W : JetKernelTreeFullSpace D.p (P j)) :
        (M W).val = f (D.rem (j + 1) W.val) := by
      change (N (L W)).val = _
      rw [hN, hL]
      rfl
    let a := f (D.oldLocal (H (j + 1)))
    let c := f ((D.kin (j + 1) z).smul (-1))
    let q := jetLocalQuartic D.p ((H (j + 1)) (Fin.last (j + 1))).1.2.2
    have hloc := D.preparedLocalMass_lt_top (H (j + 1)) (κ := κ) (Q (j + 1)).scale_pos
      (Q (j + 1)).rho_pos.le
    change ((q.normAt κ b (s (j + 1)) + c.normAt κ b (s (j + 1))) +
      a.normAt κ b (s (j + 1))) < ⊤ at hloc
    obtain ⟨hqc, ha⟩ := ENNReal.add_lt_top.mp hloc
    obtain ⟨hq, hc⟩ := ENNReal.add_lt_top.mp hqc
    let a' : JetKernelFiniteInputSpace D.p (Q (j + 1)) := ⟨a, ha⟩
    let c' : JetKernelFiniteInputSpace D.p (Q (j + 1)) := ⟨c, hc⟩
    let q' : JetKernelFiniteInputSpace D.p (Q (j + 1)) := ⟨q, hq⟩
    have he (x : E) : U (j + 1) x =
        ((((O j x).map (f ∘ D.rem (j + 1))).insert a'.val).insert c'.val).insert q'.val := by
      change D.rootInput (H (j + 1)) (((O j x).map (D.rem (j + 1))).insert
        (D.oldLocal (H (j + 1)))) = _
      simp only [KernelChart.rootInput, ite_eq_right (Nat.succ_ne_zero j), map_insert, map_map]
      rfl
    apply contract (j + 1) hj
    rw [show U (j + 1) = _ from funext he]
    exact (((ho.map (f ∘ D.rem (j + 1)) M hM).insert a').insert c').insert q'

end TiltedIsing.Impl.RG.Packet3
