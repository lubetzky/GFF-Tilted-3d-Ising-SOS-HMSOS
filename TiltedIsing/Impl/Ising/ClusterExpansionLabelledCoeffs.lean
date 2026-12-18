-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterExpansionMarkedComponents

/-!
# Labelled coefficients for the marked-component convolution

The unrooted and rooted coefficients use distinguishable free slots. Relabeling a
compatible subset accounts for the factorial in the unrooted coefficient. The rooted
coefficient uses the sealed Ursell coefficient on the graph with its root fixed.
-/

@[expose] public section

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open RGExternalDraft
open scoped BigOperators Classical

variable {P V W : Type}

/-- The partition coefficient with distinguishable slots indexed by `V`. -/
def labelledPartitionCoeff [Fintype P] (V : Type) [Fintype V] [DecidableEq V]
    (I : PolymerRel P) (w : P → ℂ) : ℂ :=
  ∑ x : V → P, if SeparatedLabels I x then ∏ a, w (x a) else 0

/-- The rooted coefficient before division by the factorial of the free-slot count. -/
def labelledRootedCoeff [Fintype P] (V : Type) [Fintype V] [DecidableEq V] {I : PolymerRel P}
    (hI : HardCore I) (w : P → ℂ) (r : P) : ℂ :=
  ∑ x : V → P,
    (∑ G : SimpleGraph (Option V),
      if G.Preconnected then polymerGraphActivity hI (rootLabels r x) G else 0) *
        ∏ a, w (x a)

private theorem separatedLabels_iff [Fintype V] [DecidableEq V] {I : PolymerRel P}
    (hI : HardCore I) (x : V → P) :
    SeparatedLabels I x ↔ Function.Injective x ∧ compatibleFamily I (Finset.univ.image x) := by
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · intro a b hab
      by_contra h
      exact hs a b h (hab ▸ hI.1 (x a))
    · intro p hp q hq hpq
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
      exact hs a b (fun h => hpq (congrArg x h))
  · rintro ⟨hinj, hcompat⟩ a b hab
    exact hcompat (x a) (Finset.mem_image_of_mem x (Finset.mem_univ _))
      (x b) (Finset.mem_image_of_mem x (Finset.mem_univ _)) (fun h => hab (hinj h))

private def labelingEquiv [Fintype V] [DecidableEq V] (s : Finset P) :
    {x : V → P // Function.Injective x ∧ Finset.univ.image x = s} ≃ (V ≃ ↥s) where
  toFun x := Equiv.ofBijective
    (fun a => ⟨x.val a, (congrArg (fun t : Finset P => x.val a ∈ t) x.property.2).mp
      (Finset.mem_image_of_mem x.val (Finset.mem_univ a))⟩)
    ⟨fun a b heq => x.property.1 (congrArg Subtype.val heq), fun b => by
      have hb : b.val ∈ Finset.univ.image x.val :=
        (congrArg (fun t : Finset P => b.val ∈ t) x.property.2).mpr b.property
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
      exact ⟨a, Subtype.ext ha⟩⟩
  invFun e := ⟨fun a => (e a).val, ⟨Subtype.val_injective.comp e.injective, by
    ext b
    constructor
    · intro hb
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
      exact (e a).property
    · intro hb
      obtain ⟨a, ha⟩ := e.surjective ⟨b, hb⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, congrArg Subtype.val ha⟩⟩⟩
  left_inv _ := rfl
  right_inv e := Equiv.ext fun a => Subtype.ext rfl

private theorem labelledPartitionCoeff_fiber [Fintype P] [Fintype V] [DecidableEq V]
    (I : PolymerRel P) (w : P → ℂ) (s : Finset P) (hs : s.card = Fintype.card V) :
    (∑ x ∈ (Finset.univ.filter (Function.Injective : (V → P) → Prop)).filter
        (fun x => Finset.univ.image x = s),
      if compatibleFamily I (Finset.univ.image x) then ∏ a, w (x a) else 0) =
      ((Fintype.card V).factorial : ℂ) *
        (if compatibleFamily I s then ∏ p ∈ s, w p else 0) := by
  let f := fun x : V → P =>
    if compatibleFamily I (Finset.univ.image x) then ∏ a, w (x a) else 0
  have hmem (x : V → P) :
      x ∈ (Finset.univ.filter Function.Injective).filter (fun x => Finset.univ.image x = s) ↔
        Function.Injective x ∧ Finset.univ.image x = s := by simp
  change (∑ x ∈ _, f x) = _
  rw [Finset.sum_subtype _ hmem f]
  rw [← (labelingEquiv (V := V) s).symm.sum_comp (fun x => f x.val)]
  have hl (e : V ≃ ↥s) : Finset.univ.image (fun a => (e a).val) = s :=
    ((labelingEquiv s).symm e).property.2
  have hp (e : V ≃ ↥s) : (∏ a, w (e a).val) = ∏ p ∈ s, w p :=
    (e.prod_comp (fun p => w p.val)).trans (Finset.prod_coe_sort s w)
  have hc : Fintype.card (V ≃ ↥s) = (Fintype.card V).factorial := by
    let e : V ≃ ↥s := Fintype.equivOfCardEq (by simpa using hs.symm)
    exact Fintype.card_equiv e
  have hvalue (e : V ≃ ↥s) : f (((labelingEquiv s).symm e).val) =
      if compatibleFamily I s then ∏ p ∈ s, w p else 0 := by
    change (if compatibleFamily I (Finset.univ.image (fun a => (e a).val)) then
      ∏ a, w (e a).val else 0) = _
    rw [hl e, hp e]
  simp_rw [hvalue]
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]

/-- Each compatible subset of the required size has a factorial number of labelings. -/
theorem labelledPartitionCoeff_eq [Fintype P] [Fintype V] [DecidableEq V] {I : PolymerRel P}
    (hI : HardCore I) (w : P → ℂ) :
    labelledPartitionCoeff V I w =
      ((Fintype.card V).factorial : ℂ) * polymerPartitionCoeff I w (Fintype.card V) := by
  classical
  let tuples := Finset.univ.filter (Function.Injective : (V → P) → Prop)
  let image : (V → P) → Finset P := fun x => Finset.univ.image x
  let subsets := (Finset.univ : Finset P).powersetCard (Fintype.card V)
  have hm (x : V → P) (hx : x ∈ tuples) : image x ∈ subsets := by
    apply Finset.mem_powersetCard_univ.mpr
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hx).2, Finset.card_univ]
  calc
    labelledPartitionCoeff V I w =
        ∑ x ∈ tuples, if compatibleFamily I (image x) then ∏ a, w (x a) else 0 := by
      unfold labelledPartitionCoeff
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      rw [separatedLabels_iff hI]
      by_cases hx : Function.Injective x <;> simp [hx, image]
    _ = ∑ s ∈ subsets, ∑ x ∈ tuples.filter (fun x => image x = s),
        if compatibleFamily I (image x) then ∏ a, w (x a) else 0 :=
      (Finset.sum_fiberwise_of_maps_to hm _).symm
    _ = ((Fintype.card V).factorial : ℂ) * polymerPartitionCoeff I w (Fintype.card V) := by
      rw [polymerPartitionCoeff, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      exact labelledPartitionCoeff_fiber I w s (Finset.mem_powersetCard_univ.mp hs)

private theorem separatedLabels_rootLabels {I : PolymerRel P}
    (hI : HardCore I) (r : P) (x : V → P) :
    SeparatedLabels I (rootLabels r x) ↔
      SeparatedLabels I x ∧ ∀ a, ¬ I (x a) r := by
  constructor
  · intro h
    exact ⟨fun a b hab => h (some a) (some b) (fun h => hab (Option.some.inj h)),
      fun a => h (some a) none (by simp)⟩
  · rintro ⟨h, hr⟩ (a | a) (b | b) hab
    · exact (hab rfl).elim
    · exact fun hi => hr b (hI.2 r (x b) hi)
    · exact hr a
    · exact h a b (fun he => hab (congrArg some he))

/-- The unrestricted graph sum on the rooted vertices enforces the deletion at the root. -/
theorem sum_markedGraphActivity_eq_labelledPartitionCoeff [Fintype P] [Fintype V] [DecidableEq V]
    {I : PolymerRel P} (hI : HardCore I) (w : P → ℂ) (r : P) :
    (∑ x : V → P, (∑ G : SimpleGraph (Option V),
      polymerGraphActivity hI (rootLabels r x) G) * ∏ a, w (x a)) =
      labelledPartitionCoeff V I (maskedActivity I w r) := by
  unfold labelledPartitionCoeff
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_polymerGraphActivity hI (rootLabels r x), separatedLabels_rootLabels hI]
  by_cases hx : SeparatedLabels I x
  · by_cases hr : ∀ a, ¬ I (x a) r
    · rw [ite_eq_left ⟨hx, hr⟩, one_mul, ite_eq_left hx]
      exact Finset.prod_congr rfl (fun a _ => (ite_eq_right (hr a)).symm)
    · obtain ⟨a, ha⟩ : ∃ a, I (x a) r := by simpa only [not_forall, not_not] using hr
      rw [ite_eq_right (fun h => hr h.2), zero_mul, ite_eq_left hx]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      exact ite_eq_left ha
  · rw [ite_eq_right (fun h => hx h.1), zero_mul, ite_eq_right hx]

private def graphComapEquiv (e : W ≃ V) : SimpleGraph V ≃ SimpleGraph W where
  toFun G := G.comap e
  invFun G := G.comap e.symm
  left_inv G := by ext; simp
  right_inv G := by ext; simp

private theorem connectedGraphSum_comp [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {I : PolymerRel P}
    (hI : HardCore I) (x : V → P) (e : W ≃ V) :
    (∑ G : SimpleGraph W, if G.Preconnected then polymerGraphActivity hI (x ∘ e) G else 0) =
      ∑ G : SimpleGraph V, if G.Preconnected then polymerGraphActivity hI x G else 0 := by
  symm
  apply Fintype.sum_equiv (graphComapEquiv e)
  intro G
  let g := SimpleGraph.Iso.comap e G
  have hiff : G.Preconnected ↔ (G.comap e).Preconnected :=
    ⟨fun h => h.map g.symm.toHom g.symm.surjective, fun h => h.map g.toHom g.surjective⟩
  change (if G.Preconnected then polymerGraphActivity hI x G else 0) =
    if (G.comap e).Preconnected then polymerGraphActivity hI (x ∘ e) (G.comap e) else 0
  by_cases h : G.Preconnected
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    exact (polymerGraphActivity_iso hI x g).symm
  · rw [ite_eq_right h, ite_eq_right (h ∘ hiff.mpr)]

private theorem labelledRootedCoeff_eq_sum_ursell [Fintype P] [Fintype V] [DecidableEq V]
    {I : PolymerRel P} (hI : HardCore I) (w : P → ℂ) (r : P) :
    labelledRootedCoeff V hI w r =
      ∑ y : Fin (Fintype.card V) → P,
        ursellCoefficient I (Fin.cons r y) * ∏ i, w (y i) := by
  let e := (Fintype.equivFin V).symm
  let a := e.symm.arrowCongr (Equiv.refl P)
  let b := (finSuccEquiv (Fintype.card V)).trans (Equiv.optionCongr e)
  unfold labelledRootedCoeff
  apply Fintype.sum_equiv a
  intro x
  have hb : rootLabels r x ∘ b = Fin.cons r (a x) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [b]
    · simp [a, b]
  rw [ursellCoefficient_eq_sum_polymerGraphActivity hI, ← hb,
    connectedGraphSum_comp hI (rootLabels r x) b]
  have hp : (∏ i, w (a x i)) = ∏ i, w (x i) :=
    e.prod_comp (fun i => w (x i))
  rw [hp]

/-- The labelled rooted sum is the sealed rooted coefficient times the free-slot factorial. -/
theorem labelledRootedCoeff_eq [Fintype P] [Fintype V] [DecidableEq V] {I : PolymerRel P}
    (hI : HardCore I) (w : P → ℂ) (r : P) :
    labelledRootedCoeff V hI w r =
      ((Fintype.card V).factorial : ℂ) * rootedClusterCoeff I w r (Fintype.card V) := by
  rw [labelledRootedCoeff_eq_sum_ursell, rootedClusterCoeff, mul_comm]
  exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm

end TiltedIsing.Impl.ClusterExpansion
