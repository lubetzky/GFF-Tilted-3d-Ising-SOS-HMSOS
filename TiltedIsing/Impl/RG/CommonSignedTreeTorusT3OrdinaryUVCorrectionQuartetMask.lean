-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionQuartetSection
import Mathlib.Tactic.Ring

/-! # Independent native masks on the lifted receiving quartet -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Native image addresses with the four original emitted colours fixed.
The upper permutation is kept as a separate part of a masked row. -/
abbrev UVTaggedPhysicalQuartetAddress {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (c : Fin 4 → Fin 2) :=
  (∀ i, UVTaggedPhysicalReceivingAddress G (c i)) × Equiv.Perm (Fin 4)

/-- Convert all four positions simultaneously to their native image
addresses, keeping the upper permutation. Coincident lifted positions
are allowed in all four slots. -/
@[expose] noncomputable def uvTaggedPhysicalQuartetEmbedding
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (root : HexCoord)
    (c : Fin 4 → Fin 2) (V : Finset Pt) :
    ((Fin 4 → V) × Equiv.Perm (Fin 4)) ↪ UVTaggedPhysicalQuartetAddress G c :=
  ⟨fun a => (fun i => (uvTaggedPhysicalReceivingLiftEquiv G root (c i)).symm (a.1 i).val, a.2),
    fun _ _ h => Prod.ext (funext fun i => Subtype.ext
      ((uvTaggedPhysicalReceivingLiftEquiv G root (c i)).symm.injective
        (congrFun (congrArg Prod.fst h) i)))
      (congrArg (fun t : UVTaggedPhysicalQuartetAddress G c => t.2) h)⟩

/-- An address is in the complete quartet window exactly when all
four original lifts lie in the section. There is no permutation or
distinctness restriction at this completion step. -/
theorem mem_uvTaggedPhysicalQuartet_complete
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (root : HexCoord)
    (c : Fin 4 → Fin 2) (V : Finset Pt) (a : UVTaggedPhysicalQuartetAddress G c) :
    a ∈ Finset.univ.map (uvTaggedPhysicalQuartetEmbedding G root c V) ↔
      ∀ i, uvTaggedPhysicalReceivingLiftEquiv G root (c i) (a.1 i) ∈ V := by
  classical
  rw [Finset.mem_map]
  constructor
  · rintro ⟨b, _, rfl⟩ i
    change uvTaggedPhysicalReceivingLiftEquiv G root (c i)
      ((uvTaggedPhysicalReceivingLiftEquiv G root (c i)).symm (b.1 i).val) ∈ V
    rw [Equiv.apply_symm_apply]
    exact (b.1 i).property
  · intro h
    refine ⟨(fun i => ⟨_, h i⟩, a.2), Finset.mem_univ _, Prod.ext (funext fun i => ?_) rfl⟩
    exact (uvTaggedPhysicalReceivingLiftEquiv G root (c i)).symm_apply_apply (a.1 i)

/-- A pinned quartet belongs to the complete section for every
incoming permutation, including when all four lifted positions coincide. -/
theorem uvTaggedPhysicalQuartet_pin
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (root : HexCoord)
    (c : Fin 4 → Fin 2) (V : Finset Pt)
    (hx : torusFirstStepModeCoordinates root ∈ V) (σ : Equiv.Perm (Fin 4)) :
    ∃ a ∈ Finset.univ.map (uvTaggedPhysicalQuartetEmbedding G root c V), a.2 = σ ∧
      ∀ i, uvTaggedPhysicalReceivingLiftEquiv G root (c i) (a.1 i) =
        torusFirstStepModeCoordinates root := by
  let x : V := ⟨torusFirstStepModeCoordinates root, hx⟩
  let e := uvTaggedPhysicalQuartetEmbedding G root c V
  refine ⟨e (fun _ => x, σ), Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩, rfl, fun i => ?_⟩
  exact (uvTaggedPhysicalReceivingLiftEquiv G root (c i)).apply_symm_apply x.val

private theorem masked_sum_eq_complete_sub_add {A R : Type*} [DecidableEq A] [AddCommGroup R]
    (W F : Finset A) (full principal : A → R) (hzero : ∀ a ∉ F, principal a = 0) :
    (∑ a ∈ W, full a) = (∑ a ∈ F, principal a) - (∑ a ∈ F \ W, principal a) +
      ∑ a ∈ W, (full a - principal a) := by
  have hp : (∑ a ∈ W, principal a) = ∑ a ∈ F ∩ W, principal a := by
    symm
    exact Finset.sum_subset (Finset.inter_subset_right) fun a ha hn =>
      hzero a fun hf => hn (Finset.mem_inter.mpr ⟨hf, ha⟩)
  have hs : F \ (F ∩ W) = F \ W := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hf : (∑ a ∈ F \ (F ∩ W), principal a) + (∑ a ∈ F ∩ W, principal a) =
      ∑ a ∈ F, principal a := Finset.sum_sdiff Finset.inter_subset_left
  rw [Finset.sum_sub_distrib, hp, ← hs, ← hf]
  abel

/-- On the original native mask of image tuples and ordered tests,
the completed plane receiving product has the signed native principal
omission and the retained row differences. The latter keep all
receiving exits, including images outside the plane section. A single
native BBF multiplier is used in all three sums. -/
theorem uvTaggedPhysicalQuartet_maskedReceiving_eq_plane_sub_omitted_add_exits
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0) (root : HexCoord)
    (p : Fin 4 → Fin (Fintype.card X[T]) × Fin 2)
    (hbal : (Finset.univ.filter fun i => (p i).2 = 0).card =
      (Finset.univ.filter fun i => (p i).2 ≠ 0).card)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : Fin 4 → JetLeg × Q[T]) (n : ℕ) {unit : ℂ} (hunit : unit ≠ 0)
    (W : Finset (UVTaggedPhysicalQuartetAddress G (Prod.snd ∘ p))) (B : Polynomial ℂ) :
    let c := Prod.snd ∘ p
    let o := physicalT3UVMatchedSiteLift T root
    let s i := o (rgBerezinCoordinateIndex T (p i).1)
    let e := uvTaggedPhysicalQuartetEmbedding G root c V
    let gauge i := if c i = 0 then torusFirstTreesBlackSiteGauge G.twist (s i)
      else torusFirstTreesWhiteSiteGauge G.twist (s i)
    let R (a : UVTaggedPhysicalQuartetAddress G c) i :=
      uvTaggedLiftedReceivingJets G S O cut r root (p i).1 (G.sites (a.1 i).val.1).1 (a.1 i).val.2
        (c i) (u (a.2 i)).1.1 (u (a.2 i)).2 n ix
    let sign (σ : Equiv.Perm (Fin 4)) := Polynomial.C (σ.sign : ℂ)
    let full (a : UVTaggedPhysicalQuartetAddress G c) :=
      B * sign a.2 * ∏ i, ((R a i).1 + (R a i).2)
    let principal (a : UVTaggedPhysicalQuartetAddress G c) :=
      B * sign a.2 * ∏ i, (R a i).1
    let plane (a : (Fin 4 → V) × Equiv.Perm (Fin 4)) :=
      B * sign a.2 * Polynomial.C (∏ i, gauge i) * ∏ i,
        uvTaggedPlaneReceivingColumnJet G S O cut unit ix u (a.2 i) (c i)
          (torusFirstStepModeCoordinates (s i)) (a.1 i) n
    (∑ a ∈ W, full a) =
      (∑ a, plane a) - (∑ a ∈ Finset.univ.map e \ W, principal a) +
        ∑ a ∈ W, (full a - principal a) := by
  classical
  intro c o s e gauge R sign full principal plane
  have hz a (ha : a ∉ Finset.univ.map e) : principal a = 0 := by
    have hn : ¬ ∀ i, uvTaggedPhysicalReceivingLiftEquiv G root (c i) (a.1 i) ∈ V :=
      fun hf => ha ((mem_uvTaggedPhysicalQuartet_complete G root c V a).mpr hf)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hR : (R a i).1 = 0 := by
      rw [uvTaggedPhysicalReceivingLiftEquiv_apply] at hi
      unfold R uvTaggedLiftedReceivingJets
      dsimp only
      exact congrArg Prod.fst (ite_eq_right fun h => hi h.1)
    change B * sign a.2 * (∏ i, (R a i).1) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hR, mul_zero]
  have hp (a : (Fin 4 → V) × Equiv.Perm (Fin 4)) : principal (e a) = plane a := by
    have h := uvTaggedPhysicalQuartet_principalProduct_eq_plane G S O cut hr root p hbal ix u
      a.2 a.1 n hunit
    dsimp only at h
    change B * sign a.2 * (∏ i, (R (e a) i).1) = _
    have h' : (∏ i, (R (e a) i).1) =
        Polynomial.C (∏ i, gauge i) * ∏ i,
          uvTaggedPlaneReceivingColumnJet G S O cut unit ix u (a.2 i) (c i)
            (torusFirstStepModeCoordinates (s i)) (a.1 i) n := h
    rw [h', ← mul_assoc]
  have he : (∑ a ∈ Finset.univ.map e, principal a) = ∑ a, plane a := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => hp a
  rw [← he]
  exact masked_sum_eq_complete_sub_add W (Finset.univ.map e) full principal hz

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
