-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorFiniteSum
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedBounds
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySectorGas
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCost

/-! # The absolute envelopes of the signed auxiliary coefficient -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "Sector" => U.sectorEquiv s

/-- A summand at an actual active window has an injective encoding by a
separated family of raw groups. Its enlarged block and union are preserved. -/
theorem auxiliaryGasSummand_familyEmbedding
    (h₃ : AuxiliarySectorVerticalActive Sector) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset (U.family.Plaquette (some s))) :
    let G := auxiliaryNormalizedGasData U s t
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    let Atom := {g : G.Config // IsGroup G.ov g}
    let base := fun g : Atom => G.pattern g.val
    let window := fun g : Atom => Q g.val
    let B := SummandFiber base window P
    let F := {F : Finset G.Config // ValidFamily G.ov F}
    ∃ j : B ↪ F, ∀ b : B,
      (j b).val = b.val.map (Function.Embedding.subtype _) ∧
      mixedComponents Q (j b).val = {(j b).val} ∧ mixedFamilyPattern Q (j b).val = P := by
  intro G Q Atom base window B F
  let val : Atom ↪ G.Config := Function.Embedding.subtype _
  obtain ⟨ebase, hbase⟩ := auxiliaryGasCompatibleFamily_embedding U s h₃ t
  let j (b : B) : F := ebase ⟨b.val, b.property.1.2.1⟩
  have hj : Function.Injective j := by
    intro b c he
    apply Subtype.ext
    have he' := ebase.injective he
    exact congrArg (fun a : {A : Finset Atom // Compatible base A} => a.val) he'
  have jval (b : B) : (j b).val = b.val.map val := hbase _
  have hblock (b : B) : mixedComponents Q (j b).val = {(j b).val} := by
    let r : ↥(b.val : Set Atom) → ↥((j b).val : Set G.Config) := fun a =>
      ⟨a.val.val, jval b ▸ Finset.mem_map_of_mem val a.property⟩
    have hr : Function.Surjective r := by
      intro a
      have ha : a.val ∈ b.val.map val :=
        (congrArg (fun F : Finset G.Config => a.val ∈ F) (jval b)).mp
          (Finset.mem_coe.mp a.property)
      obtain ⟨g, hg, he⟩ := Finset.mem_map.mp ha
      exact ⟨⟨g, hg⟩, Subtype.ext he⟩
    let f : ((overlapGraph window).induce (b.val : Set Atom)) →g
        ((overlapGraph Q).induce ((j b).val : Set G.Config)) :=
      ⟨r, fun {a c} h => ⟨fun he => h.1 (Subtype.ext he), h.2⟩⟩
    have hc := b.property.1.2.2.map f hr
    have hn : (j b).val.Nonempty := by rw [jval b]; exact b.property.1.1.map
    apply (overlapPartition_unique Q (j b).val _ ?_).symm
    refine ⟨by simp, ?_, ?_⟩
    · intro A hA
      rw [Finset.mem_singleton.mp hA]
      exact ⟨hn, hc⟩
    · intro A hA A' hA' hne
      exact (hne ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hA').symm)).elim
  have hpattern (b : B) : mixedFamilyPattern Q (j b).val = P := by
    rw [← b.property.2, jval b]
    ext p
    simp only [mixedFamilyPattern, Finset.mem_biUnion, Finset.mem_map, window]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hp⟩
      exact ⟨a, ha, hp⟩
    · rintro ⟨a, ha, hp⟩
      exact ⟨a.val, ⟨a, ha, rfl⟩, hp⟩
  exact ⟨⟨j, hj⟩, fun b => ⟨jval b, hblock b, hpattern b⟩⟩

/-- The signed connected-window coefficients are bounded by the sum of
their actual termwise absolute thin and fat envelopes. Reindexing into
raw compatible group configurations preserves every activity factor
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasActiveContactCoefficient_le_envelopes_uniform :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
      (R : ℝ) (hR : 2 ≤ R) (P : Finset (U.family.Plaquette (some s))),
      ENNReal.ofReal |auxiliaryGasActiveContactCoefficient U s h₃ β L hL R hR t P| ≤
        auxiliaryGasRegroupedThinEnvelope U s h₃ β L hL R hR t P +
        auxiliaryGasRegroupedFatEnvelope U s h₃ β L hL R hR t P := by
  obtain ⟨t₀, hs⟩ := interfaceAuxiliaryPrimitive_eq_sectorGas U
  refine ⟨t₀, ?_⟩
  intro t ht s h₃ β L hL R hR P
  let G := auxiliaryNormalizedGasData U s t
  let D := auxiliaryNormalizedGasData U s 0
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset (U.family.Plaquette (some s)) := fun g => G.pattern g.val
  let window : Atom → Finset (U.family.Plaquette (some s)) := fun g => Q g.val
  let B := SummandFiber base window P
  let F := {F : Finset G.Config // ValidFamily G.ov F}
  let val : Atom ↪ G.Config := Function.Embedding.subtype _
  obtain ⟨j, hj⟩ := auxiliaryGasSummand_familyEmbedding U s h₃ β L hL R hR t P
  have jval (b : B) : (j b).val = b.val.map val := (hj b).1
  let w (b : B) := ∏ a ∈ b.val, G.weight a.val
  have hw (b : B) : G.weight (familyConfig (j b).val) = w b := by
    rw [familyConfig_prod G.ov G.weight (fun _ _ h => GasData.weight_add h)
      G.weight_zero _ (j b).property, jval b, Finset.prod_map]
    rfl
  have hsF := (hs t ht s).1
  unfold auxiliarySectorGasPresentation at hsF
  rw [ite_eq_left h₃] at hsF
  have hsW : Summable (fun b : B => |w b|) := by
    have hs' := hsF.comp_injective j.injective
    refine hs'.congr fun b => ?_
    change ‖∏ g ∈ (j b).val, G.weight g‖ = |w b|
    rw [← hw b, familyConfig_prod G.ov G.weight (fun _ _ h => GasData.weight_add h)
      G.weight_zero _ (j b).property, Real.norm_eq_abs]
  have habs : |∑' b : B, w b| ≤ ∑' b : B, |w b| := by
    have hh : Summable (fun b : B => ‖w b‖) := by simpa [Real.norm_eq_abs] using hsW
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hh
  let mass (f : F) : ℝ :=
    ∑ g ∈ f.val.filter (fun g =>
      ((D.pattern g).card : ℝ) ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g),
        ((D.pattern g).card : ℝ)
  let threshold := β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ)
  let x (f : F) := if mixedComponents Q f.val = {f.val} ∧ mixedFamilyPattern Q f.val = P ∧
    threshold ≤ mass f then G.absWeight (familyConfig f.val) else 0
  let y (f : F) := if mixedComponents Q f.val = {f.val} ∧ mixedFamilyPattern Q f.val = P ∧
    mass f < threshold then G.absWeight (familyConfig f.val) else 0
  change ENNReal.ofReal |∑' b : B, w b| ≤ (∑' f : F, x f) + ∑' f : F, y f
  refine (ENNReal.ofReal_le_ofReal habs).trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun b => abs_nonneg (w b)) hsW, ← ENNReal.tsum_add]
  apply ENNReal.summable.tsum_le_tsum_of_inj j j.injective (fun _ _ => zero_le)
  intro b
  have hab : ENNReal.ofReal |w b| = G.absWeight (familyConfig (j b).val) := by
    rw [← hw b]
    rfl
  rw [hab]
  have hblock : mixedComponents Q (j b).val = {(j b).val} := (hj b).2.1
  have hpattern : mixedFamilyPattern Q (j b).val = P := (hj b).2.2
  by_cases hh : threshold ≤ mass (j b)
  · simp [x, y, hblock, hpattern, hh, not_lt_of_ge hh]
  · simp [x, y, hblock, hpattern, hh, lt_of_not_ge hh]
  exact ENNReal.summable

/-- The coefficient envelope bound on a specified auxiliary matching. -/
theorem auxiliaryGasActiveContactCoefficient_le_envelopes :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀
      (h₃ : AuxiliarySectorVerticalActive Sector) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
      (R : ℝ) (hR : 2 ≤ R) (P : Finset (U.family.Plaquette (some s))),
      ENNReal.ofReal |auxiliaryGasActiveContactCoefficient U s h₃ β L hL R hR t P| ≤
        auxiliaryGasRegroupedThinEnvelope U s h₃ β L hL R hR t P +
        auxiliaryGasRegroupedFatEnvelope U s h₃ β L hL R hR t P := by
  obtain ⟨t₀, h₀⟩ := auxiliaryGasActiveContactCoefficient_le_envelopes_uniform U
  exact ⟨t₀, fun t ht => h₀ t ht s⟩

end
end TiltedIsing.Impl.RG
