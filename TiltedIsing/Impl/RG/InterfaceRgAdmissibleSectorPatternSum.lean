-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedGroups
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasSum
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternNonempty
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCost
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSeparation
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySectorGas

/-! # Signed coefficient factorization after auxiliary enlargement -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s

private def auxiliaryGasBaseFamilyEquiv
    (hS : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    let G := auxiliaryNormalizedGasData U s t
    let Atom := {g : G.Config // IsGroup G.ov g}
    let base : Atom → Finset (U.family.Plaquette (some s)) := fun g => G.pattern g.val
    {B : Finset G.Config // ValidFamily G.ov B} ≃ {B : Finset Atom // Compatible base B} := by
  intro G Atom base
  let val : Atom ↪ G.Config := Function.Embedding.subtype _
  refine
    { toFun := fun B => ⟨B.val.subtype (IsGroup G.ov), ?_⟩
      invFun := fun B => ⟨B.val.map val, ?_⟩
      left_inv := fun B => Subtype.ext (Finset.subtype_map_of_mem B.2.1)
      right_inv := fun B => Subtype.ext ?_ }
  · intro a ha b hb hab
    exact pattern_disjoint_of_separated G
      (B.2.2 a.val (Finset.mem_subtype.mp ha) b.val (Finset.mem_subtype.mp hb)
        (fun h => hab (Subtype.ext h)))
  · refine ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hg
      exact a.property
    · intro g hg g' hg' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hg
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hg'
      exact separated_of_pattern_disjoint G
        (fun x _ => auxiliaryNormalizedGas_object_foot_nonempty U s t hS x)
        (B.2 ha hb (fun h => hne (congrArg val h)))
  · ext a
    rw [Finset.mem_subtype, Finset.mem_map]
    exact ⟨fun ⟨b, hb, he⟩ => (Subtype.ext he : b = a) ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- Forgetting the group proofs embeds a family of compatible atoms into
the actual separated configurations of the same gas. -/
theorem auxiliaryGasCompatibleFamily_embedding
    (hS : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    let G := auxiliaryNormalizedGasData U s t
    let Atom := {g : G.Config // IsGroup G.ov g}
    let base : Atom → Finset (U.family.Plaquette (some s)) := fun g => G.pattern g.val
    ∃ e : {B : Finset Atom // Compatible base B} ↪ {B : Finset G.Config // ValidFamily G.ov B},
      ∀ B, (e B).val = B.val.map (Function.Embedding.subtype _) := by
  exact ⟨(auxiliaryGasBaseFamilyEquiv U s hS t).symm.toEmbedding, fun _ => rfl⟩

/-- An absolutely summable signed family factors into the coefficients of
its enlarged overlap blocks. The compatible-family weights retain all
labels and multiplicities. -/
theorem signedGasSum_eq_patternSum_of_summable {Atom Face : Type*}
    [DecidableEq Atom] [DecidableEq Face]
    (base window : Atom → Finset Face) (w : Atom → ℝ)
    (hne : ∀ a, (window a).Nonempty) (hsub : ∀ a, base a ⊆ window a)
    (hs : Summable (fun B : {B : Finset Atom // Compatible base B} => ‖∏ a ∈ B.val, w a‖)) :
    (∑' B : {B : Finset Atom // Compatible base B}, ∏ a ∈ B.val, w a) =
      ∑' F : PatternCollection Face,
        ∏ P : F.val, ∑' B : SummandFiber base window P.val, ∏ a ∈ B.val, w a := by
  let e := gasEquiv base window hne hsub
  let z (d : PatternDecoration base window) : ℝ :=
    ∏ P : d.1.val, ∏ a ∈ (d.2 P).val, w a
  have hgroup (B : {B : Finset Atom // Compatible base B}) :
      (∏ a ∈ B.val, w a) = z (e B) := by
    let D := e B
    let C := patternDecorationBlocks base window D
    have hC : C = mixedComponents window B.val := gasEquiv_blocks base window hne hsub B
    have hp := mixedComponents_isOverlapPartition window B.val
    rw [← hC] at hp
    have hdis : Set.PairwiseDisjoint (C : Set (Finset Atom)) id := by
      intro F hF H hH hFH
      exact Finset.disjoint_left.mpr (fun a ha ha' => (hp.2.2 hF hH hFH a ha a ha').1 rfl)
    calc
      _ = ∏ a ∈ C.biUnion id, w a := congrArg (fun S => ∏ a ∈ S, w a) hp.1.symm
      _ = ∏ F ∈ C, ∏ a ∈ F, w a := Finset.prod_biUnion (f := w) hdis
      _ = _ := by
        change (∏ F ∈ D.1.val.attach.image (fun P => (D.2 P).val), ∏ a ∈ F, w a) = _
        rw [Finset.prod_image]
        · rfl
        · intro P _ P' _ he
          apply Subtype.ext
          have h := congrArg (mixedFamilyPattern window) he
          simpa only [(D.2 P).2.2, (D.2 P').2.2] using h
  have hz (d : PatternDecoration base window) :
      z d = ∏ a ∈ (e.symm d).val, w a := by
    rw [hgroup (e.symm d), Equiv.apply_symm_apply]
  have hs' : Summable z :=
    (e.symm.summable_iff.mpr hs.of_norm).congr fun d => (hz d).symm
  calc
    _ = ∑' d : PatternDecoration base window, z d := by
      rw [← e.symm.tsum_eq (fun B => ∏ a ∈ B.val, w a)]
      exact tsum_congr (fun d => (hz d).symm)
    _ = ∑' F : PatternCollection Face, ∑' f : ∀ P : F.val, SummandFiber base window P.val,
          ∏ P : F.val, ∏ a ∈ (f P).val, w a := hs'.tsum_sigma' (fun F => hs'.sigma_factor F)
    _ = _ := by
      apply tsum_congr
      intro F
      have hsum (P : F.val) : Summable
          (fun B : SummandFiber base window P.val => ‖∏ a ∈ B.val, w a‖) := by
        let j (B : SummandFiber base window P.val) : {B : Finset Atom // Compatible base B} :=
          ⟨B.val, B.2.1.2.1⟩
        apply hs.comp_injective (i := j)
        intro B B' h
        exact Subtype.ext (congrArg (fun C : {F : Finset Atom // Compatible base F} => C.val) h)
      exact interfaceGas_tsum_pi_prod _ _ hsum

/-- With absolute summability of the signed active auxiliary gas, its
sum is the disjoint-pattern completion of its actual enlarged-window
coefficients. Each coefficient sums the real activities of the actual
connected decorations of that window (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_tsum_eq_enlargedPatternSum
    (hS : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) :
    let G := auxiliaryNormalizedGasData U s t
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose
    let Atom := {g : G.Config // IsGroup G.ov g}
    let base : Atom → Finset (U.family.Plaquette (some s)) := fun g => G.pattern g.val
    let window : Atom → Finset (U.family.Plaquette (some s)) := fun g => Q g.val
    Summable (fun g : G.Config => ‖G.weight g‖) →
      (∑' g : G.Config, G.weight g) =
        ∑' F : PatternCollection (U.family.Plaquette (some s)),
          ∏ P : F.val, ∑' B : SummandFiber base window P.val, ∏ g ∈ B.val, G.weight g.val := by
  intro G Q Atom base window hs
  let ebase := auxiliaryGasBaseFamilyEquiv U s hS t
  let efam := markedGasFamilyEquiv G.ov G.ov_symm
  have hsub (a : Atom) : base a ⊆ window a := by
    have h := ((auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose_spec.1 a.val).1
    have hp : (auxiliaryNormalizedGasData U s 0).pattern a.val = G.pattern a.val :=
      congrArg (fun f => a.val.support.biUnion f) (auxiliaryGas_foot_eq U s 0 t)
    change G.pattern a.val ⊆ Q a.val
    rw [← hp]
    exact h
  have hne (a : Atom) : (window a).Nonempty :=
    (auxiliaryNormalizedGas_group_pattern_nonempty U s t hS a.val a.property).mono (hsub a)
  let val : Atom ↪ G.Config := Function.Embedding.subtype _
  let w (a : Atom) := G.weight a.val
  have hweight (B : {B : Finset Atom // Compatible base B}) :
      G.weight (efam (ebase.symm B)) = ∏ a ∈ B.val, w a := by
    let F := ebase.symm B
    change G.weight (familyConfig F.val) = _
    calc
      _ = ∏ g ∈ F.val, G.weight g :=
        familyConfig_prod G.ov G.weight (fun _ _ h => GasData.weight_add h) G.weight_zero F.val F.2
      _ = ∏ a ∈ B.val, w a := by
        change (∏ g ∈ B.val.map val, G.weight g) = _
        rw [Finset.prod_map]
        rfl
  let e := efam.symm.trans ebase
  have he (B : {B : Finset Atom // Compatible base B}) :
      G.weight (e.symm B) = ∏ a ∈ B.val, w a := hweight B
  have hsum : Summable (fun B : {B : Finset Atom // Compatible base B} =>
      ‖∏ a ∈ B.val, w a‖) :=
    (e.symm.summable_iff.mpr hs).congr fun B => congrArg norm (he B)
  calc
    _ = ∑' B : {B : Finset Atom // Compatible base B}, ∏ a ∈ B.val, w a := by
      rw [← e.symm.tsum_eq G.weight]
      exact tsum_congr he
    _ = _ := signedGasSum_eq_patternSum_of_summable base window w hne hsub hsum

/-- The positive primitive completion on every active auxiliary matching
is the signed disjoint-pattern sum of its own enlarged coefficients.
The common lower bound on the weight temperature supplies absolute
convergence (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem interfaceAuxiliaryPrimitive_eq_enlargedPatternSum_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
      let G := auxiliaryNormalizedGasData U s t
      let Q := (auxiliaryGas_exists_enlargedGroupWindows U s hS β L hL R hR).choose
      let Atom := {g : G.Config // IsGroup G.ov g}
      let base : Atom → Finset (U.family.Plaquette (some s)) := fun g => G.pattern g.val
      let window : Atom → Finset (U.family.Plaquette (some s)) := fun g => Q g.val
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (∑' F : PatternCollection (U.family.Plaquette (some s)),
          ∏ P : F.val, ∑' B : SummandFiber base window P.val, ∏ g ∈ B.val, G.weight g.val) := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_sectorGas U
  refine ⟨t₀, ?_⟩
  intro t ht s hS β L hL R hR G Q Atom base window
  have h := ht₀ t ht s
  dsimp only at h
  unfold auxiliarySectorGasPresentation at h
  rw [ite_eq_left hS] at h
  let e := markedGasFamilyEquiv G.ov G.ov_symm
  have hs : Summable (fun g : G.Config => ‖G.weight g‖) := by
    apply e.summable_iff.mp
    refine h.1.congr fun F => ?_
    exact congrArg norm (familyConfig_prod G.ov G.weight
      (fun _ _ h => GasData.weight_add h) G.weight_zero F.val F.2).symm
  rw [h.2, ← G.weight_tsum_eq, auxiliaryGas_tsum_eq_enlargedPatternSum U s hS β L hL R hR t hs]

end
end TiltedIsing.Impl.RG
