-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedFiniteSwitchCarrier
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionWeights
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionFiniteMarks
public import TiltedIsing.Impl.Interface.InterfacePerturbedConcreteCarrier
import TiltedIsing.Impl.Interface.InterfaceMarkedHistoryBijection

/-! # Probability of specified groups and marks in a finite marked law

See the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], where the connections are
counted: for specified families of groups, simultaneous deletion in
the positive history law bounds the probability that all of them are present by the product of
`exp(2 epsilon |P|) e^{-(beta-epsilon) E}`, and, given the histories, specified marks have
probability at most the product of their activities `w_X`.

Here this is proved for the finite marked law of a cutoff (a finite list of groups and a finite list
of labels): the normalized weights `wt / Z` of `InterfacePerturbedFiniteSwitchCarrier`.  The group
type, the change sets and the energies are generic.  The two geometric inputs are the per-group
change count `|change g| <= 2 |P(g)| + E(g)` and `U.threshold <= beta`;
disjointness of the change sets is not needed, since `(X u Y) symmDiff Y = X \ Y`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open scoped Classical symmDiff
noncomputable section

section Generic

variable {α : Type*} [DecidableEq α] {C₀ : ℕ} (U : InterfacePerturbation C₀)
  (w : Option U.family.Sector) (compatible : α → α → Prop)
  (change : α → Finset (U.family.Plaquette w)) (β : ℝ)
  (ref : Finset (U.family.Plaquette w)) (energy : α → ℝ)

/-- The marginal weight of a group list: the sum of the marked weights over all mark lists in the
label cutoff `J`. -/
def interfacePerturbedGroupMarginal (J : Finset (U.family.Label w)) (G : Finset α) : ℝ :=
  ∑ M ∈ J.powerset, interfacePerturbedMarkedStateWeight U.family w change β ref energy (G, M)

theorem interfacePerturbedGroupMarginal_nonneg (J : Finset (U.family.Label w)) (G : Finset α) :
    0 ≤ interfacePerturbedGroupMarginal U w change β ref energy J G :=
  Finset.sum_nonneg fun M _ =>
    interfacePerturbedMarkedStateWeight_nonneg U.family w change β ref energy (G, M)

/-- Given a group list, specified marks have probability at most the product of their activities
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: successive deletion and conditional independence of the marks bound the probability of a prescribed collection of groups and marks by a product containing the factors
`w_X`): the marked weights of the mark lists containing `Mk` sum to at most
`∏_{x ∈ Mk} w_x` times the marginal weight. -/
theorem interfacePerturbedMarks_specified_le (J Mk : Finset (U.family.Label w))
    (G : Finset α) :
    (∑ M ∈ J.powerset.filter (fun M => Mk ⊆ M),
        interfacePerturbedMarkedStateWeight U.family w change β ref energy (G, M)) ≤
      (∏ x ∈ Mk, interfacePositiveMarkWeight U.family β w x) *
        interfacePerturbedGroupMarginal U w change β ref energy J G := by
  set I := interfacePerturbedToggleFaces U.family w ref change G with hI
  set E := ∑ g ∈ G, energy g with hE
  have hb : ∀ x, 0 ≤ interfacePositiveMarkWeight U.family β w x *
      interfacePerturbedMarkIndicator U.family β w I x := by
    intro x
    unfold interfacePositiveMarkWeight interfacePerturbedMarkIndicator contactIndicator
    refine mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))) ?_
    split_ifs <;> norm_num
  have hχ : ∀ x, interfacePerturbedMarkIndicator U.family β w I x ≤ 1 := by
    intro x
    unfold interfacePerturbedMarkIndicator contactIndicator
    split_ifs <;> norm_num
  have hχ0 : ∀ x, 0 ≤ interfacePerturbedMarkIndicator U.family β w I x := by
    intro x
    unfold interfacePerturbedMarkIndicator contactIndicator
    split_ifs <;> norm_num
  have hw0 : ∀ x, 0 ≤ interfacePositiveMarkWeight U.family β w x := fun x =>
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))
  let b := fun x => interfacePositiveMarkWeight U.family β w x *
      interfacePerturbedMarkIndicator U.family β w I x
  have hbw : ∀ x, b x ≤ interfacePositiveMarkWeight U.family β w x := fun x => by
    simpa only [b, mul_one] using
      mul_le_mul_of_nonneg_left (hχ x) (hw0 x)
  have hweight (M : Finset (U.family.Label w)) :
      interfacePerturbedMarkedStateWeight U.family w change β ref energy (G, M) =
        Real.exp (-β * E) * ∏ x ∈ M, b x := rfl
  unfold interfacePerturbedGroupMarginal
  simp_rw [hweight]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  -- the map `M ↦ M \ Mk` is injective on the mark lists containing `Mk`
  have hinj : Set.InjOn (fun M : Finset (U.family.Label w) => M \ Mk)
      ((J.powerset.filter (fun M => Mk ⊆ M) : Finset _) : Set _) := by
    intro M hM M' hM' h
    have hMk1 : Mk ⊆ M := (Finset.mem_filter.mp hM).2
    have hMk2 : Mk ⊆ M' := (Finset.mem_filter.mp hM').2
    have := congrArg (fun S => S ∪ Mk) h
    simpa only [Finset.sdiff_union_of_subset hMk1, Finset.sdiff_union_of_subset hMk2] using this
  have himg : (J.powerset.filter (fun M => Mk ⊆ M)).image (fun M => M \ Mk) ⊆ J.powerset := by
    intro N hN
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hN
    exact Finset.mem_powerset.mpr
      ((Finset.sdiff_subset).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1))
  calc (∑ M ∈ J.powerset.filter (fun M => Mk ⊆ M), ∏ x ∈ M, b x)
      ≤ ∑ M ∈ J.powerset.filter (fun M => Mk ⊆ M),
          (∏ x ∈ Mk, interfacePositiveMarkWeight U.family β w x) * ∏ x ∈ M \ Mk, b x := by
        refine Finset.sum_le_sum fun M hM => ?_
        have hMk1 : Mk ⊆ M := (Finset.mem_filter.mp hM).2
        rw [← Finset.prod_sdiff hMk1, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun x _ => hb x) fun x _ => hbw x)
          (Finset.prod_nonneg fun x _ => hb x)
    _ = (∏ x ∈ Mk, interfacePositiveMarkWeight U.family β w x) *
        ∑ M ∈ J.powerset.filter (fun M => Mk ⊆ M), ∏ x ∈ M \ Mk, b x := by
        rw [Finset.mul_sum]
    _ ≤ (∏ x ∈ Mk, interfacePositiveMarkWeight U.family β w x) * ∑ M ∈ J.powerset, ∏ x ∈ M, b x := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun x _ => hw0 x)
        rw [← Finset.sum_image (f := fun N => ∏ x ∈ N, b x) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg
          (fun N _ _ => Finset.prod_nonneg fun x _ => hb x)

/-- The symmetric difference of the toggled interfaces of `G` and `G \ S` lies in the changes of
the deleted groups (no disjointness is needed). -/
theorem interfacePerturbedToggleFaces_symmDiff_subset (G S : Finset α) (hS : S ⊆ G) :
    interfacePerturbedToggleFaces U.family w ref change G ∆
        interfacePerturbedToggleFaces U.family w ref change (G \ S) ⊆ S.biUnion change := by
  intro p hp
  have hG : G.biUnion change = S.biUnion change ∪ (G \ S).biUnion change := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨g, hg, hp⟩
      by_cases hgS : g ∈ S
      · exact Or.inl ⟨g, hgS, hp⟩
      · exact Or.inr ⟨g, ⟨hg, hgS⟩, hp⟩
    · rintro (⟨g, hg, hp⟩ | ⟨g, ⟨hg, _⟩, hp⟩)
      · exact ⟨g, hS hg, hp⟩
      · exact ⟨g, hg, hp⟩
  unfold interfacePerturbedToggleFaces at hp
  rw [hG] at hp
  simp only [Finset.mem_symmDiff, Finset.mem_union] at hp ⊢
  tauto

/-- **Simultaneous deletion in the marginal group law** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the marginal weight
of a group list `G` containing `S` is at most `exp(2 eps size - (beta - eps) E(S))` times the
marginal weight of `G \ S`, where `eps = normC e^{-normc beta}`, provided the changes of the
deleted groups satisfy `|change g| <= 2 pat g + E g`. -/
theorem interfacePerturbedGroupMarginal_deletion (hβ : U.threshold ≤ β)
    (J : Finset (U.family.Label w)) (G S : Finset α) (hS : S ⊆ G) (pat : α → ℕ)
    (hchange : ∀ g ∈ S, ((change g).card : ℝ) ≤ 2 * (pat g : ℝ) + energy g) :
    interfacePerturbedGroupMarginal U w change β ref energy J G ≤
      Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) * (∑ g ∈ S, (pat g : ℝ)) -
          (β - U.normC * Real.exp (-U.normc * β)) * ∑ g ∈ S, energy g) *
        interfacePerturbedGroupMarginal U w change β ref energy J (G \ S) := by
  set ε := U.normC * Real.exp (-U.normc * β) with hε
  set I := interfacePerturbedToggleFaces U.family w ref change G with hI
  set I' := interfacePerturbedToggleFaces U.family w ref change (G \ S) with hI'
  set Eg := ∑ g ∈ S, energy g with hEg
  set Er := ∑ g ∈ G \ S, energy g with hEr
  have hEG : ∑ g ∈ G, energy g = Er + Eg := (Finset.sum_sdiff hS).symm
  have hmar (G' : Finset α) :
      interfacePerturbedGroupMarginal U w change β ref energy J G' =
        (∏ x ∈ J, Real.exp (min (contactActivity U.family β w x) 0))⁻¹ *
          Real.exp (-β * (∑ g ∈ G', energy g) +
            ∑ x ∈ J, contactActivity U.family β w x *
              contactIndicator U.family w x (interfacePerturbedToggleFaces U.family w ref change G')) := by
    have h := (interfacePerturbedPositiveMarks_finiteList U.family β w
      (interfacePerturbedToggleFaces U.family w ref change G') J (∑ g ∈ G', energy g)).2.1
    have hκ : 0 < ∏ x ∈ J, Real.exp (min (contactActivity U.family β w x) 0) :=
      Finset.prod_pos fun x _ => Real.exp_pos _
    rw [h]
    unfold interfacePerturbedGroupMarginal interfacePerturbedMarkedStateWeight
    field_simp
  have hsize : (((I \ I') ∪ (I' \ I)).card : ℝ) ≤ 2 * ((∑ g ∈ S, pat g : ℕ) : ℝ) + Eg := by
    have hsub : (I \ I') ∪ (I' \ I) ⊆ S.biUnion change := by
      have := interfacePerturbedToggleFaces_symmDiff_subset U w change ref G S hS
      rwa [Finset.symmDiff_def] at this
    have h1 : (((I \ I') ∪ (I' \ I)).card : ℝ) ≤ ∑ g ∈ S, ((change g).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine h1.trans ?_
    calc ∑ g ∈ S, ((change g).card : ℝ) ≤ ∑ g ∈ S, (2 * (pat g : ℝ) + energy g) :=
          Finset.sum_le_sum hchange
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; ring
  have hratio := interfacePerturbedPositiveDeletionRatio_of_difference_bound U β hβ w
    (interfaceFiniteKeep U.family w (fun _ => True) J) I I' Er Eg (∑ g ∈ S, pat g) hsize
  have hR (K : Finset (U.family.Plaquette w)) :
      restrictedContactEnergy U.family β w (interfaceFiniteKeep U.family w (fun _ => True) J) K =
        ∑ x ∈ J, contactActivity U.family β w x * contactIndicator U.family w x K := by
    rw [restrictedContactEnergy_finiteKeep]
    simp [interfaceFiniteLabels]
  rw [hR, hR] at hratio
  rw [div_le_iff₀ (Real.exp_pos _)] at hratio
  have hcast : ((∑ g ∈ S, pat g : ℕ) : ℝ) = ∑ g ∈ S, (pat g : ℝ) := by push_cast; rfl
  rw [hcast] at hratio
  have hratio' : Real.exp (-β * (∑ g ∈ G, energy g) + ∑ x ∈ J, contactActivity U.family β w x *
        contactIndicator U.family w x (interfacePerturbedToggleFaces U.family w ref change G)) ≤
      Real.exp (2 * ε * ∑ g ∈ S, (pat g : ℝ)) * Real.exp (-(β - ε) * Eg) *
        Real.exp (-β * (∑ g ∈ G \ S, energy g) + ∑ x ∈ J, contactActivity U.family β w x *
          contactIndicator U.family w x
            (interfacePerturbedToggleFaces U.family w ref change (G \ S))) := by
    rw [hEG]
    exact hratio
  have hκ : 0 ≤ (∏ x ∈ J, Real.exp (min (contactActivity U.family β w x) 0))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun x _ => (Real.exp_pos _).le)
  have hexp : Real.exp (2 * ε * ∑ g ∈ S, (pat g : ℝ) - (β - ε) * Eg) =
      Real.exp (2 * ε * ∑ g ∈ S, (pat g : ℝ)) * Real.exp (-(β - ε) * Eg) := by
    rw [← Real.exp_add]; ring_nf
  rw [hmar G, hmar (G \ S), hexp]
  calc _ ≤ (∏ x ∈ J, Real.exp (min (contactActivity U.family β w x) 0))⁻¹ *
          (Real.exp (2 * ε * ∑ g ∈ S, (pat g : ℝ)) * Real.exp (-(β - ε) * Eg) *
            Real.exp (-β * (∑ g ∈ G \ S, energy g) + ∑ x ∈ J, contactActivity U.family β w x *
              contactIndicator U.family w x
                (interfacePerturbedToggleFaces U.family w ref change (G \ S)))) :=
        mul_le_mul_of_nonneg_left hratio' hκ
    _ = _ := by ring

/-- **Specified groups and marks in the finite marked law** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the normalized
mass of the marked states containing the groups `S` and the marks `Mk` is at most
`exp(2 eps Σ_S |P| - (β - eps) Σ_S E) ∏_{Mk} w_x`.  Marks are bounded by the product of their
activities given the histories, groups by simultaneous deletion; the hypotheses are the per-group
change counts of the deleted groups and `U.threshold ≤ β`. -/
theorem interfacePerturbedMarkedState_specified_le (hβ : U.threshold ≤ β)
    (L : Finset α) (J : Finset (U.family.Label w)) (S : Finset α) (Mk : Finset (U.family.Label w))
    (pat : α → ℕ)
    (hchange : ∀ g ∈ S, ((change g).card : ℝ) ≤ 2 * (pat g : ℝ) + energy g)
    [Fintype (InterfacePerturbedMarkedState U.family w compatible L J)] :
    (∑ s : InterfacePerturbedMarkedState U.family w compatible L J,
        if S ⊆ s.1.1 ∧ Mk ⊆ s.1.2 then
          interfacePerturbedMarkedStateWeight U.family w change β ref energy s.1 else 0) ≤
      (Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) * (∑ g ∈ S, (pat g : ℝ)) -
          (β - U.normC * Real.exp (-U.normc * β)) * ∑ g ∈ S, energy g) *
        ∏ x ∈ Mk, interfacePositiveMarkWeight U.family β w x) *
      ∑ s : InterfacePerturbedMarkedState U.family w compatible L J,
        interfacePerturbedMarkedStateWeight U.family w change β ref energy s.1 := by
  set Gs := L.powerset.filter (fun G : Finset α => (G : Set α).Pairwise compatible) with hGs
  set BND := Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) * (∑ g ∈ S, (pat g : ℝ)) -
          (β - U.normC * Real.exp (-U.normc * β)) * ∑ g ∈ S, energy g) with hBND
  set PM := ∏ x ∈ Mk, interfacePositiveMarkWeight U.family β w x with hPM
  have hBND0 : 0 ≤ BND := (Real.exp_pos _).le
  have hPM0 : 0 ≤ PM := Finset.prod_nonneg fun x _ =>
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))
  rw [interfaceMarkedState_sum_eq U.family w compatible L J
      (fun s => if S ⊆ s.1 ∧ Mk ⊆ s.2 then
        interfacePerturbedMarkedStateWeight U.family w change β ref energy s else 0),
    interfaceMarkedState_sum_eq U.family w compatible L J
      (fun s => interfacePerturbedMarkedStateWeight U.family w change β ref energy s)]
  have hZ : (∑ G ∈ Gs, ∑ M ∈ J.powerset,
      interfacePerturbedMarkedStateWeight U.family w change β ref energy (G, M)) =
      ∑ G ∈ Gs, interfacePerturbedGroupMarginal U w change β ref energy J G := rfl
  rw [hZ]
  have hsplit : (∑ G ∈ Gs, ∑ M ∈ J.powerset, if S ⊆ (G, M).1 ∧ Mk ⊆ (G, M).2 then
        interfacePerturbedMarkedStateWeight U.family w change β ref energy (G, M) else 0) =
      ∑ G ∈ Gs.filter (fun G => S ⊆ G), ∑ M ∈ J.powerset.filter (fun M => Mk ⊆ M),
        interfacePerturbedMarkedStateWeight U.family w change β ref energy (G, M) := by
    rw [Finset.sum_filter (s := Gs)]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hG : S ⊆ G
    · simp only [hG, ite_true, true_and, Finset.sum_filter]
    · simp [hG]
  rw [hsplit]
  calc _ ≤ ∑ G ∈ Gs.filter (fun G => S ⊆ G), PM *
        interfacePerturbedGroupMarginal U w change β ref energy J G :=
      Finset.sum_le_sum fun G _ => interfacePerturbedMarks_specified_le U w change β ref energy J Mk G
    _ ≤ ∑ G ∈ Gs.filter (fun G => S ⊆ G), PM * (BND *
        interfacePerturbedGroupMarginal U w change β ref energy J (G \ S)) := by
      refine Finset.sum_le_sum fun G hG => mul_le_mul_of_nonneg_left ?_ hPM0
      exact interfacePerturbedGroupMarginal_deletion U w change β ref energy hβ J G S
        (Finset.mem_filter.mp hG).2 pat (fun g hg => hchange g hg)
    _ = (BND * PM) * ∑ G ∈ Gs.filter (fun G => S ⊆ G),
        interfacePerturbedGroupMarginal U w change β ref energy J (G \ S) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun G _ => by ring
    _ ≤ (BND * PM) * ∑ G ∈ Gs, interfacePerturbedGroupMarginal U w change β ref energy J G := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hBND0 hPM0)
      have hinj : Set.InjOn (fun G : Finset α => G \ S)
          ((Gs.filter (fun G => S ⊆ G) : Finset _) : Set _) := by
        intro G hG G' hG' h
        have h1 : S ⊆ G := (Finset.mem_filter.mp hG).2
        have h2 : S ⊆ G' := (Finset.mem_filter.mp hG').2
        have := congrArg (fun T => T ∪ S) h
        simpa only [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] using this
      have himg : (Gs.filter (fun G => S ⊆ G)).image (fun G => G \ S) ⊆ Gs := by
        intro G' hG'
        obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hG'
        obtain ⟨hG1, _⟩ := Finset.mem_filter.mp hG
        obtain ⟨hG2, hG3⟩ := Finset.mem_filter.mp hG1
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          ((Finset.sdiff_subset).trans (Finset.mem_powerset.mp hG2)),
          hG3.mono (by simp)⟩
      rw [← Finset.sum_image (f := fun G' =>
        interfacePerturbedGroupMarginal U w change β ref energy J G') hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg
        (fun G' _ _ => interfacePerturbedGroupMarginal_nonneg U w change β ref energy J G')
    _ = _ := by ring

end Generic

end
end TiltedIsing.Impl.Interface
