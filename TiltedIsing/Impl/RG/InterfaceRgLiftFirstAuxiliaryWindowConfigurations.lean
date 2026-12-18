-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowInclusion

/-! # Exact restriction of ambient configurations to the torus window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set Relation TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
local notation "G" => auxiliaryLiftFirstTorusWindowGas U hn M P root
local notation "K" => auxiliaryLiftFirstNormalizedGasData U s₀
local notation "f" => auxiliaryLiftFirstWindowBlockEmbedding U hn M P
local notation "label" => auxiliaryLiftFirstWindowMarkLabel U hn M P root
local notation "decoration" => auxiliaryLiftFirstWindowMarkDecoration U hn M P root
local notation "E" => auxiliaryLiftFirstWindowObjectEmbedding U hn M P root

private theorem requiredBlocks_image (t : ℝ) (m : (G t).Lab) (k : (G t).Mk m) :
    (K t).req (label m) (decoration m k) = ((G t).req m k).map f := by
  cases m
  · exact (Finset.map_empty _).symm
  · rfl

private theorem ambientObject_foot (t : ℝ) (o : (G t).Obj) :
    (K t).foot (E t o) = (G t).foot o := by
  cases o <;> rfl

private theorem ambientObject_weight (t : ℝ) (o : (G t).Obj) (l : ℕ) :
    (K t).objWeight (E t o) l = (G t).objWeight o l := by
  rcases o with B | ⟨m, k⟩
  · change Real.exp (-t * (f B).val.history.excess) ^ l = Real.exp (-t * B.val.val.history.excess) ^ l
    let h := (U.sectorEquiv.apply_symm_apply S₀).symm
    have excessCast {A B : InterfaceMatchingSector} (eq : A = B) (X : AuxiliaryLiftFirstNormalizedBlock A) :
        ((Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock eq)) X).val.history.excess =
          X.val.history.excess := by
      subst B
      rfl
    exact congrArg (fun u : ℝ => Real.exp (-t * u) ^ l) (excessCast h B.val)
  · rfl

private theorem ambient_valid_iff (t : ℝ) (g : (G t).Config) :
    (K t).Valid (g.embDomain (E t)) ↔ (G t).Valid g := by
  let I := E t
  let g' := g.embDomain I
  have bval (B : (G t).Comp) : g' (.inl (f B)) = g (.inl B) :=
    Finsupp.embDomain_apply_self I g (.inl B)
  have mval (m : (G t).Lab) (k : (G t).Mk m) :
      g' (.inr ⟨label m, decoration m k⟩) = g (.inr ⟨m, k⟩) :=
    Finsupp.embDomain_apply_self I g (.inr ⟨m, k⟩)
  have mem (o : (K t).Obj) (ho : g' o ≠ 0) : ∃ x : (G t).Obj, I x = o := by
    rw [← Finsupp.mem_support_iff, Finsupp.support_embDomain] at ho
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp ho
    exact ⟨x, hx⟩
  have block (B : (K t).Comp) (hB : g' (.inl B) ≠ 0) : ∃ A : (G t).Comp, f A = B := by
    obtain ⟨A | ⟨m, k⟩, h⟩ := mem _ hB
    · exact ⟨A, Sum.inl.inj h⟩
    · cases h
  constructor
  · intro h
    refine ⟨fun B => bval B ▸ h.1 (f B), ?_, ?_⟩
    · intro A B hA hB hne
      exact h.2.1 (f A) (f B) (bval A ▸ hA) (bval B ▸ hB) (fun h => hne ((f).injective h))
    · rintro ⟨m, k⟩ hm A hA
      apply (bval A) ▸ h.2.2 ⟨label m, decoration m k⟩ (mval m k ▸ hm) (f A) _
      change f A ∈ (K t).req (label m) (decoration m k)
      rw [requiredBlocks_image U hn M P root t m k]
      exact Finset.mem_map_of_mem f hA
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro B
      by_cases hz : g' (.inl B) = 0
      · exact hz ▸ Nat.zero_le 1
      · obtain ⟨A, rfl⟩ := block B hz
        exact bval A ▸ h.1 A
    · intro A B hA hB hne
      obtain ⟨C, rfl⟩ := block A hA
      obtain ⟨D, rfl⟩ := block B hB
      exact h.2.1 C D (bval C ▸ hA) (bval D ▸ hB) (hne ∘ congrArg f)
    · intro m hm B hB
      obtain ⟨A | ⟨x, k⟩, he⟩ := mem (.inr m) hm
      · cases he
      · change Sum.inr ⟨label x, decoration x k⟩ = Sum.inr m at he
        cases he
        change B ∈ (K t).req (label x) (decoration x k) at hB
        rw [requiredBlocks_image U hn M P root t x k] at hB
        obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
        exact bval A ▸ h.2.2 ⟨x, k⟩ (mval x k ▸ hm) A hA

private theorem ambient_isGroup_iff (t : ℝ) (g : (G t).Config) :
    IsGroup (K t).ov (g.embDomain (E t)) ↔ IsGroup (G t).ov g := by
  let I := E t
  let g' := g.embDomain I
  have supp : g'.support = g.support.map I := Finsupp.support_embDomain I g
  have mem (a : (G t).Obj) : I a ∈ g'.support ↔ a ∈ g.support := by
    rw [supp, Finset.mem_map]
    exact ⟨fun ⟨x, hx, he⟩ => I.injective he ▸ hx, fun h => ⟨a, h, rfl⟩⟩
  have hr (a b : (G t).Obj) : SuppRel (K t).ov g' (I a) (I b) ↔ SuppRel (G t).ov g a b := by
    have foot (o : (G t).Obj) : (K t).foot (I o) = (G t).foot o :=
      ambientObject_foot U hn M P root t o
    simp only [SuppRel, mem, GasData.ov, foot]
  have hz : g' ≠ 0 ↔ g ≠ 0 := by
    change g.embDomain I ≠ 0 ↔ g ≠ 0
    rw [← Finsupp.embDomain_zero I]
    exact not_congr Finsupp.embDomain_inj
  constructor
  · intro hg
    refine ⟨hz.mp hg.1, ?_⟩
    intro a ha b hb
    haveI : Nonempty (G t).Obj := ⟨a⟩
    let back := Function.invFun I
    have left : Function.LeftInverse back I := Function.leftInverse_invFun I.injective
    have step (x y : (K t).Obj) (hxy : SuppRel (K t).ov g' x y) :
        SuppRel (G t).ov g (back x) (back y) := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp (supp ▸ hxy.1)
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (supp ▸ hxy.2.1)
      rw [left x, left y]
      exact (hr x y).mp hxy
    have path := hg.2 (I a) ((mem a).mpr ha) (I b) ((mem b).mpr hb)
    simpa only [Function.onFun, left a, left b] using ReflTransGen.lift back step _ _ path
  · intro hg
    refine ⟨hz.mpr hg.1, ?_⟩
    intro a ha b hb
    have ha' : a ∈ g'.support := ha
    have hb' : b ∈ g'.support := hb
    rw [supp] at ha' hb'
    obtain ⟨x, hx, hxa⟩ := Finset.mem_map.mp ha'
    obtain ⟨y, hy, hyb⟩ := Finset.mem_map.mp hb'
    rw [← hxa, ← hyb]
    exact ReflTransGen.lift I (fun x y => (hr x y).mpr) _ _ (hg.2 x hx y hy)

/-- The inclusion of the actual window gas preserves validity, the complete
raw pattern and the signed weight, with the same multiplicity on each
ambient object. -/
theorem auxiliaryLiftFirstWindowConfiguration_inclusion (t : ℝ) (g : (G t).Config) :
    let g' := g.embDomain (E t)
    ((K t).Valid g' ↔ (G t).Valid g) ∧
      (K t).pattern g' = (G t).pattern g ∧ (K t).weight g' = (G t).weight g ∧
      (IsGroup (K t).ov g' ↔ IsGroup (G t).ov g) := by
  intro g'
  have hv := ambient_valid_iff U hn M P root t g
  refine ⟨hv, ?_, ?_, ambient_isGroup_iff U hn M P root t g⟩
  · ext p
    simp only [g', GasData.pattern, Finsupp.support_embDomain, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, hp⟩
      exact ⟨o, ho, ambientObject_foot U hn M P root t o ▸ hp⟩
    · rintro ⟨o, ho, hp⟩
      exact ⟨E t o, ⟨o, ho, rfl⟩, (ambientObject_foot U hn M P root t o).symm ▸ hp⟩
  · change (K t).weight (g.embDomain (E t)) = _
    simp only [GasData.weight, hv, Finsupp.prod_embDomain]
    congr 1
    exact Finsupp.prod_congr (fun o _ => ambientObject_weight U hn M P root t o (g o))

/-- Restrict a supported, valid ambient term without changing its exact
reference pattern or its weight. The inverse is unique because the
object inclusion is injective. -/
theorem auxiliaryLiftFirstWindowConfiguration_exists (t : ℝ)
    (g : (K t).Config) (hv : (K t).Valid g) :
    let S := U.sectorEquiv s₀
    let Q := cast (congrArg (fun D : InterfaceMatchingSector =>
      TorusPartialMatching (diagonalLattice D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) P
    ((quotientHoneycomb _).induce P.support).Connected →
    (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s₀ t g) : Set _) ⊆ Q.support →
    ∃! w : (G t).Config, w.embDomain (E t) = g := by
  intro S Q hP hW
  obtain ⟨w, hw⟩ := (Finsupp.mem_range_embDomain_iff (E t) g).mpr
    (auxiliaryLiftFirstWindowObjectEmbedding_support U hn M P root t g hv hP hW)
  exact ⟨w, hw, fun w' hw' => Finsupp.embDomain_inj.mp (hw'.trans hw.symm)⟩

end
end TiltedIsing.Impl.RG
