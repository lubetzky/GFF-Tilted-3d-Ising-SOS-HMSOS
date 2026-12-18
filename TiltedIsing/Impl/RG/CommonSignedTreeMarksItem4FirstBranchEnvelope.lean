-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksCanonicalEnvelope

/-! # Normal value majorant for the actual shell-zero branching rows

The first input degree slack pays the finite complete-color choices.
Use the counted Wick envelope of the same ordered row, with its sibling
factorial, before summing any selected data. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal BigOperators InnerProductSpace

private theorem item4_envelope_mono_mass {N : ℕ} (f e : Fin N → ℕ)
    (m M : Fin N → ℝ) (h₀ : ∀ i, 0 ≤ m i) (h₁ : ∀ i, m i ≤ M i)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hLam : 0 ≤ lam) :
    jetPropagatorMarkDatumEnvelope f e m a τ lam ≤ jetPropagatorMarkDatumEnvelope f e M a τ lam := by
  unfold jetPropagatorMarkDatumEnvelope
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => h₀ i) (fun i _ => h₁ i))
    (by positivity)

/-- The normalized signed datum in pretrim units, on any common
complete-colour child mass profile. The sibling factorial is included. -/
theorem item4_datum_pretrim_bound_of_colorMass
    {p : Fin 2 → ℝ × ℝ} {n : ℕ} (a : JetKernelOneStepColorDatum (n + 1))
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ)
    (K : Fin (n + 1) → JetKernel p) (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤)
    (ζ : ℂ) (hζ : ζ ≠ 0) (e : Fin (n + 1) → ℝ)
    (hm : ∀ i, a.inputMass (fun j => wickJoinedReweight (K j) κ s) κ s
      (fun j => ((b ^ (a.degree j + 2) * Real.sqrt s ^ (a.degree j + 2) : ℝ) : ℂ)) i ≤
      e i) :
    (wickJoinedReweight (((JetKernel.oneStepColorContraction g (n + 1) a K).smul
      ((n + 1).factorial : ℂ)⁻¹).normalize ζ) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal (jetPropagatorMarkDatumEnvelope (fun i => a.degree i + 2) a.retained
        e (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ)) := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  let c (i : Fin (n + 1)) : ℂ :=
    ((b ^ (a.family.words i).length * Real.sqrt s ^ (a.family.words i).length : ℝ) : ℂ)
  let L := JetKernelOneStepColorDatum.joinedUnitData a S hb hκ K hK c
  have hc : c = fun i => ((b ^ (a.degree i + 2) * Real.sqrt s ^ (a.degree i + 2) : ℝ) : ℂ) := by
    funext i
    change ((b ^ (a.family.words i).length * Real.sqrt s ^ (a.family.words i).length : ℝ) : ℂ) =
      ((b ^ (a.degree i + 2) * Real.sqrt s ^ (a.degree i + 2) : ℝ) : ℂ)
    rw [a.length]
  let V := (JetKernel.oneStepColorContraction g (n + 1) a K).smul ((n + 1).factorial : ℂ)⁻¹
  let α₀ : ℝ := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ₀ : ℝ := Real.sqrt cΓ / b
  let lam₀ : ℝ := c₁ / cΓ
  have h₀ : (wickJoinedReweight (V.normalize ζ) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal (L.norm α₀ τ₀) :=
    JetKernelOneStepColorDatum.normalized_joinedPretrim_le a S hb hκ ζ hζ K hK
  let m := a.inputMass (fun i => wickJoinedReweight (K i) κ s) κ s c
  have hα : 0 ≤ α₀ := by dsimp [α₀]; positivity
  have hτ : 0 ≤ τ₀ := div_nonneg (Real.sqrt_nonneg _) hb.le
  have hLam : 0 ≤ lam₀ := div_nonneg S.line_pos.le S.gram_pos.le
  have h₁ : L.norm α₀ τ₀ ≤ jetPropagatorMarkDatumEnvelope
      (fun i => a.degree i + 2) a.retained m α₀ τ₀ lam₀ :=
    jetPropagatorMarkDatumEnvelope_bound _ _ _ _ _ _ hα hτ hLam L
  have hₘ (i : Fin (n + 1)) : 0 ≤ m i := by
    unfold m JetKernelOneStepColorDatum.inputMass
    positivity
  have hₘ' (i : Fin (n + 1)) : m i ≤ e i := by
    unfold m
    rw [hc]
    exact hm i
  exact h₀.trans (ENNReal.ofReal_le_ofReal (h₁.trans
    (item4_envelope_mono_mass _ _ _ _ hₘ hₘ' _ _ _ hα hτ hLam)))

private theorem item4_firstBranch_bound_of_colorMass
    {p : Fin 2 → ℝ × ℝ} {n : ℕ} (a : JetKernelOneStepColorDatum (n + 1))
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ)
    (K : Fin (n + 1) → JetKernel p) (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤)
    (e : ℕ → ℝ)
    (hm : ∀ i, a.inputMass (fun j => wickJoinedReweight (K j) κ s) κ s
      (fun j => ((b ^ (a.degree j + 2) * Real.sqrt s ^ (a.degree j + 2) : ℝ) : ℂ)) i ≤
      e (a.degree i)) :
    wickJoinedNormAt ((JetKernel.oneStepColorContraction g (n + 1) a K).smul
      ((n + 1).factorial : ℂ)⁻¹) κ b (s / 2) ≤
      ENNReal.ofReal (jetPropagatorMarkDatumEnvelope (fun i => a.degree i + 2) a.retained
        (fun i => e (a.degree i)) (1 / Real.sqrt 2) (Real.sqrt cΓ / b) (c₁ / cΓ)) := by
  let V := (JetKernel.oneStepColorContraction g (n + 1) a K).smul ((n + 1).factorial : ℂ)⁻¹
  have hnorm : V.normalize 1 = V := by
    apply JetKernel.ext_value
    funext d α x
    simp [JetKernel.normalize]
  have h := item4_datum_pretrim_bound_of_colorMass a S hb hκ K hK 1 one_ne_zero
    (fun i => e (a.degree i)) hm
  rw [show ((JetKernel.oneStepColorContraction g (n + 1) a K).smul
    ((n + 1).factorial : ℂ)⁻¹).normalize 1 = V from hnorm, norm_one, mul_one] at h
  exact (wickJoinedNormAt_half_le_reweight_pretrim V κ b s hκ S.scale_pos).trans h

private theorem item4_firstBranch_envelope_summable
    {n : ℕ} (hn : 2 ≤ n + 1) {a τ lam : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) (e E : ℕ → ℝ) (he : ∀ d, 0 ≤ e d) (hE : ∀ d, 0 ≤ E d)
    (hSum : Summable E)
    (hColor : ∀ (d f : Fin (n + 1) → ℕ)
      (S : JetKernelOneStepSelections (fun i => d i + 2) f),
      (∑ _ : JetKernelOneStepColorFiber d f S, ∏ i, e (d i)) ≤ ∏ i, E (d i)) :
    let w := fun t : JetKernelOneStepColorDatum (n + 1) =>
      jetPropagatorMarkDatumEnvelope (fun i => t.degree i + 2) t.retained
        (fun i => e (t.degree i)) a τ lam
    Summable w ∧
      (∑' t, w t) ≤ (4 / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1 : ℕ)) *
        lam ^ (n + 1 - 1) * (1 / 2 : ℝ) ^ (n + 1)) * (∑' d, E d) ^ (n + 1) := by
  classical
  intro w
  have h := jetPropagatorMarkDatumEnvelope_shifted_summable hn a τ lam ha hτ hlam hreserve
    (fun _ => E) (fun _ => hE) (fun _ => hSum) jetKernelOneStepRetainedBox
    (fun _ => Finset.Subset.refl _) (fun d f S => JetKernelOneStepColorFiber d f.val S)
    (fun d _ _ _ i => e (d i)) (fun d _ _ _ i => he (d i)) (fun d f S => hColor d f.val S)
  have hw (t : JetKernelOneStepColorDatum (n + 1)) : 0 ≤ w t := by
    unfold w jetPropagatorMarkDatumEnvelope
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => he (t.degree i))
  let v (d : Fin (n + 1) → ℕ) :=
    ∑ f : {f // f ∈ jetKernelOneStepRetainedBox d},
      ∑ S : JetKernelOneStepSelections (fun i => d i + 2) f.val,
        ∑ _ : JetKernelOneStepColorFiber d f.val S,
          jetPropagatorMarkDatumEnvelope (fun i => d i + 2) f.val (fun i => e (d i)) a τ lam
  have hReindex := jetPropagatorMarkCanonical_reindex (Nat.zero_lt_succ n) w hw
  change (∑' t, ENNReal.ofReal (w t)) = ∑' d, ENNReal.ofReal (v d) at hReindex
  have hv : ∀ d, 0 ≤ v d := h.1
  have hvSum : Summable v := h.2.1
  rw [← ENNReal.ofReal_tsum_of_nonneg hv hvSum] at hReindex
  have hf : (∑' t, ENNReal.ofReal (w t)) ≠ ⊤ :=
    fun ht => ENNReal.ofReal_ne_top (hReindex.symm.trans ht)
  have hSumW : Summable w :=
    (ENNReal.summable_toReal hf).congr (fun t => ENNReal.toReal_ofReal (hw t))
  have heq : (∑' t, w t) = ∑' d, v d := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hSumW] at hReindex
    have hh := congrArg ENNReal.toReal hReindex
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg hw), ENNReal.toReal_ofReal (tsum_nonneg hv)]
      using hh
  refine ⟨hSumW, ?_⟩
  rw [heq]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_succ] using h.2.2

/-- One common, summable value envelope bounds all the ordinary
branching data of each first-shell arity on the endpoint ball. The bound
holds for every ordered tuple of the three prepared input addresses and
for all covariance realizations satisfying the same primitive controls. -/
theorem Item4Pencil.firstBranch_nonnegativeEnvelope_of_endpointBudget
    {D : KernelChart} (κ : {x : ℝ // 0 < x}) (b B c₁ cΓ : ℝ)
    (hb : 0 < b) (hB : 1 ≤ B) (hbb : 2 * b < B) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
      0 ≤ δ → 0 ≤ r → 0 ≤ P.activity →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      let s := infraredScale D.shell 0
      let e (n : ℕ) := C * (δ + P.activity * r) * (b / B) ^ (n + 2)
      let E (n : ℕ) := (2 : ℝ) ^ (n + 2) * e n
      ∀ (n : ℕ), 2 ≤ n + 1 →
        ∃ w : JetKernelOneStepColorDatum (n + 1) → ℝ, Summable w ∧ (∀ t, 0 ≤ w t) ∧
          (∑' t, w t) ≤ (4 / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1 : ℕ)) *
            (c₁ / cΓ) ^ (n + 1 - 1) * (1 / 2 : ℝ) ^ (n + 1)) * (∑' d, E d) ^ (n + 1) ∧
          ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r,
            let u := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
            let U := D.rootInput (j := 0) (fun i => u i.val)
              (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
            ∀ (g : JetKernelOneStepPairingData D.p),
              JetKernelTreeShellControl g (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
              ∀ (ch : Fin (n + 1) → (Unit ⊕ Bool)) (t : JetKernelOneStepColorDatum (n + 1)),
                wickJoinedNormAt
                  ((JetKernel.oneStepColorContraction g (n + 1) t (fun i => U.term (ch i))).smul
                    ((n + 1).factorial : ℂ)⁻¹) κ.val b (s / 2) ≤ ENNReal.ofReal (w t) := by
  obtain ⟨C, hC, hColor⟩ := Item4Pencil.firstInput_colorEnvelope_of_endpointBudget
    (D := D) κ b B hb hB hbb
  have hlt : b < B := (lt_mul_of_one_lt_left hb (by norm_num : (1 : ℝ) < 2)).trans hbb
  obtain ⟨_, _, hDegree⟩ := Item4Pencil.firstInput_degreeEnvelope_of_endpointBudget
    (D := D) κ b B hb.le hB hlt
  refine ⟨C, hC, ?_⟩
  intro J Q P δ r hδ hr hActivity hκ hBρ hs hV h₀ s e E n hn
  obtain ⟨he, hSum, hPart, hMass⟩ := hColor P δ r hδ hr hActivity hκ hBρ hs hV h₀
  let a : ℝ := 1 / Real.sqrt 2
  let τ : ℝ := Real.sqrt cΓ / b
  let lam : ℝ := c₁ / cΓ
  let w := fun t : JetKernelOneStepColorDatum (n + 1) =>
    jetPropagatorMarkDatumEnvelope (fun i => t.degree i + 2) t.retained
      (fun i => e (t.degree i)) a τ lam
  have hE (d : ℕ) : 0 ≤ E d := mul_nonneg (by positivity) (he d)
  obtain ⟨hw, hW⟩ := item4_firstBranch_envelope_summable hn (show 0 ≤ a by positivity)
    (show 0 ≤ τ by positivity) (show 0 ≤ lam by positivity) hreserve e E he hE hSum hPart
  have hw₀ (t : JetKernelOneStepColorDatum (n + 1)) : 0 ≤ w t := by
    unfold w jetPropagatorMarkDatumEnvelope
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => he (t.degree i))
  refine ⟨w, hw, hw₀, hW, ?_⟩
  intro x hx u U g S ch t
  obtain ⟨hsum, hDeg⟩ := hDegree P δ r hδ hr hActivity hκ hBρ hs hV h₀
  let K (i : Fin (n + 1)) := U.term (ch i)
  have hK (i : Fin (n + 1)) : wickJoinedNormAt (K i) κ.val b s < ⊤ := by
    rw [← wickJoinedReweight_normAt _ _ _ _ S.scale_pos.le]
    let m (d : ℕ) := item4JoinedDegreeMass (K i) κ.val b s d
    have hle (d : ℕ) := hDeg x hx (ch i) d
    change (∑' d, m d) < ⊤
    refine (ENNReal.tsum_le_tsum hle).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  exact item4_firstBranch_bound_of_colorMass t S hb κ.property.le K hK e (hMass x hx ch t)

/-- One common, summable value envelope bounds all the ordinary
branching data of each first-shell arity on the endpoint ball. The bound
holds for every ordered tuple of the three prepared input addresses and
for all covariance realizations satisfying the same primitive controls. -/
theorem Item4Pencil.firstBranch_valueEnvelope_of_endpointBudget
    {D : KernelChart} (κ : {x : ℝ // 0 < x}) (b B c₁ cΓ : ℝ)
    (hb : 0 < b) (hB : 1 ≤ B) (hbb : 2 * b < B) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
      0 ≤ δ → 0 ≤ r → 0 ≤ P.activity →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      let s := infraredScale D.shell 0
      let e (n : ℕ) := C * (δ + P.activity * r) * (b / B) ^ (n + 2)
      let E (n : ℕ) := (2 : ℝ) ^ (n + 2) * e n
      ∀ (n : ℕ), 2 ≤ n + 1 →
        ∃ w : JetKernelOneStepColorDatum (n + 1) → ℝ, Summable w ∧
          (∑' t, w t) ≤ (4 / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1 : ℕ)) *
            (c₁ / cΓ) ^ (n + 1 - 1) * (1 / 2 : ℝ) ^ (n + 1)) * (∑' d, E d) ^ (n + 1) ∧
          ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r,
            let u := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
            let U := D.rootInput (j := 0) (fun i => u i.val)
              (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
            ∀ (g : JetKernelOneStepPairingData D.p),
              JetKernelTreeShellControl g (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
              ∀ (ch : Fin (n + 1) → (Unit ⊕ Bool)) (t : JetKernelOneStepColorDatum (n + 1)),
                wickJoinedNormAt
                  ((JetKernel.oneStepColorContraction g (n + 1) t (fun i => U.term (ch i))).smul
                    ((n + 1).factorial : ℂ)⁻¹) κ.val b (s / 2) ≤ ENNReal.ofReal (w t) := by
  obtain ⟨C, hC, h⟩ := Item4Pencil.firstBranch_nonnegativeEnvelope_of_endpointBudget
    (D := D) κ b B c₁ cΓ hb hB hbb hc₁ hcΓ hreserve
  refine ⟨C, hC, ?_⟩
  intro J Q P δ r hδ hr ha hκ hBQ hs hV h₀ s e E n hn
  obtain ⟨w, hw, _, hsum, hbound⟩ := h P δ r hδ hr ha hκ hBQ hs hV h₀ n hn
  exact ⟨w, hw, hsum, hbound⟩

end TiltedIsing.Impl.RG.Packet3
