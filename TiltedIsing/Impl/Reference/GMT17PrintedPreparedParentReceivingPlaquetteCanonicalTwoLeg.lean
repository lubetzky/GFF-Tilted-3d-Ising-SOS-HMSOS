-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePrintedTwoLeg
import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import Mathlib.Tactic

/-! # Colour masks and the canonical two-leg plaquette comparison -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

/-- The complete one-pair address set is the dependent sum of the original
retained selections and the corresponding valid colour masks. -/
@[expose] noncomputable def printedPreparedPlaquette_onePairEquiv :
    (Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2),
      JetKernelOneStepColorFiber (fun _ => 2) (fun _ => 2) S) ≃
      PrintedPreparedPlaquetteOnePair := by
  classical
  let c : {c // c ∈ Finset.range (2 + 1)} := ⟨0, by decide⟩
  let f (x : Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2),
      JetKernelOneStepColorFiber (fun _ => 2) (fun _ => 2) S) :
      PrintedPreparedPlaquetteOnePair := ⟨⟨2, c, x⟩, rfl, rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hv := congrArg Subtype.val h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp hv).2)).2
  · rintro ⟨⟨n, k, x⟩, hn, hk⟩
    change n = 2 at hn
    subst n
    have hkc : k = c := Subtype.ext hk
    subst k
    exact ⟨x, rfl⟩

/-- After a label tuple has been put in original occurrence order, its
one-pair coefficient is counted once by the canonical masks exactly when
its two fast colours balance. The two retained colours are included in
the matching mask. -/
theorem printedPreparedPlaquette_sum_originalMasks
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2))
    (a : Fin 4 → JetLeg) (v : ℂ) :
    let degree : Fin 1 → ℕ := fun _ => 2
    let color : Fin 1 → Fin 4 → Bool := fun _ i => decide ((a i).1.val % 2 = 0)
    let F := JetKernelOneStepColorFiber degree degree S
    (∑ b : F, if jetKernelOneStepWordColorMask (b.val 0) a then v else 0) =
      if ∃ b : F, b.val = color then v else 0 := by
  classical
  intro degree color F
  have he (b : F) : jetKernelOneStepWordColorMask (b.val 0) a ↔ b.val = color := by
    rw [jetKernelOneStepWordColorMask_iff]
    constructor
    · intro h
      funext i
      rw [Fin.eq_zero i]
      exact h.symm
    · intro h
      exact (congrFun h 0).symm
  simp_rw [he]
  by_cases h : ∃ b : F, b.val = color
  · obtain ⟨b, hb⟩ := h
    rw [ite_eq_left ⟨b, hb⟩, Finset.sum_eq_single_of_mem b (Finset.mem_univ b), ite_eq_left hb]
    intro b' _ hne
    exact ite_eq_right fun hb' => hne (Subtype.ext (hb'.trans hb.symm))
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => h ⟨b, hb⟩

private theorem externalFibre_order_congr {n r : ℕ}
    (a b : Fin n → FirstTreeFieldRole)
    (ha : firstTreeRoleCount a .external = r) (hb : firstTreeRoleCount b .external = r)
    (h : ∀ i, a i = .external ↔ b i = .external) (i : Fin r) :
    (firstTreeRoleFibreEnum a .external ha i).val = (firstTreeRoleFibreEnum b .external hb i).val := by
  classical
  have he : (fun i => a i = .external) = (fun i => b i = .external) := funext fun i => propext (h i)
  have hgeneral (p q : Fin n → Prop) (h : p = q)
      (dp : Fintype {j // p j}) (dq : Fintype {j // q j})
      (hp : @Fintype.card _ dp = r) (hq : @Fintype.card _ dq = r) :
      ((@Fintype.equivFinOfCardEq _ dp _ hp).symm i).val =
        ((@Fintype.equivFinOfCardEq _ dq _ hq).symm i).val := by
    subst q
    cases Subsingleton.elim dp dq
    rfl
  exact hgeneral _ _ he _ _ ha hb

/-- On a fixed one-pair selection, changing the complete colour mask
keeps the retained enumeration. The ordering of the two fast slots may
change, and the two external slots remain those of the original selection. -/
theorem printedPreparedPlaquette_retainedOrder_eq
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2))
    (b b' : JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) S)
    (i : Fin 2) :
    let role (b : JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) S) :=
      jetKernelOneStepInputRole S (fun j k => jetKernelOneStepColorRepresentative (b.val j k))
    let he (b) : firstTreeRoleCount (role b) .external = 2 := by
      rw [jetKernelOneStepInputRole_external_count]; simp
    (firstTreeRoleFibreEnum (role b) .external (he b) i).val =
      (firstTreeRoleFibreEnum (role b') .external (he b') i).val := by
  intro role he
  apply externalFibre_order_congr
  intro j
  simp only [role, jetKernelOneStepInputRole]
  split_ifs <;> simp

private theorem onePairMask_iff_orderedComplete
    (d : JetKernelOneStepColorDatum 1) (h4 : d.pairs + d.pairs + d.external = 4)
    (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position) :
    let u (j : Fin 4) := v (Fin.cast h4.symm j)
    let role := jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
    let E := jetKernelOneStepInputEnum (fun i => d.degree i + 2)
    let e : Fin (d.pairs + d.pairs + d.external) ≃
      Fin (Fintype.card (JetKernelOneStepInputSlots (fun i => d.degree i + 2))) :=
      firstTreeBalancedRoleEnum role d.balanced
    let w (k : Fin 4) := E.symm (e (Fin.cast h4.symm k))
    d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) ↔
      ∀ k : Fin 4, ((u k).1.1.val % 2 = 0 ↔ d.color (w k).1 (w k).2 = true) := by
  intro u role E e w
  have hword (k : Fin (d.degree 0 + 2)) :
      (d.family.words 0).get (Fin.cast (d.length 0).symm k) = e.symm (E ⟨0, k⟩) := by
    have hget {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → β) (k : Fin n) :
        ((List.ofFn f).map g).get (Fin.cast (by simp) k) = g (f k) := by
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, Fin.val_cast]
    exact hget (fun k => E ⟨0, k⟩) e.symm k
  have hmask : d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) ↔
      ∀ s : JetKernelOneStepInputSlots (fun i => d.degree i + 2),
        ((v (e.symm (E s))).1.1.val % 2 = 0 ↔ d.color s.1 s.2 = true) := by
    unfold JetKernelOneStepColorDatum.mask
    constructor
    · rintro h ⟨i, k⟩
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simpa only [hword, Fin.cast_cast, Fin.cast_eq_self] using h (Fin.cast (d.length 0).symm k)
    · intro h j
      simpa only [← hword, Fin.cast_cast, Fin.cast_eq_self] using h ⟨0, Fin.cast (d.length 0) j⟩
  have horder : (∀ s : JetKernelOneStepInputSlots (fun i => d.degree i + 2),
        ((v (e.symm (E s))).1.1.val % 2 = 0 ↔ d.color s.1 s.2 = true)) ↔
      ∀ k : Fin 4, ((u k).1.1.val % 2 = 0 ↔ d.color (w k).1 (w k).2 = true) := by
    constructor
    · intro h k
      simpa only [w, Equiv.apply_symm_apply, Equiv.symm_apply_apply, u] using h (w k)
    · intro h s
      have h' := h (Fin.cast h4 (e.symm (E s)))
      have hw : w (Fin.cast h4 (e.symm (E s))) = s := by simp [w]
      rw [hw] at h'
      simpa only [u, Fin.cast_cast, Fin.cast_eq_self] using h'
  exact hmask.trans horder

private theorem onePairMask_split_roles (P : Fin 4 → Prop) (b : Fin 4 → Bool) (c : Fin 2 → Bool)
    (h₀ : b 0 = true) (h₁ : b 1 = false) (hc : ∀ k : Fin 2, b (Fin.natAdd 2 k) = c k) :
    (∀ k, P k ↔ b k = true) ↔ P 0 ∧ ¬ P 1 ∧ ∀ k, P (Fin.natAdd 2 k) ↔ c k = true := by
  have h₂ : Fin.succ (1 : Fin 3) = Fin.natAdd 2 (0 : Fin 2) := rfl
  have h₃ : (Fin.succ (1 : Fin 2)).succ = Fin.natAdd 2 (1 : Fin 2) := rfl
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.succ_zero_eq_one,
    h₂, h₃, h₀, h₁, Bool.false_eq_true, iff_true, iff_false, hc]

/-- The original word's mask transported to the ordered one-pair row.
The first slot is black, the second white, and the two packet colours
are read at their original retained occurrences. -/
theorem printedPreparedPlaquette_onePair_orderedMask
    (d : JetKernelOneStepColorDatum 1) (hp : d.pairs = 1) (hn : d.external = 2)
    (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position) :
    let h4 : d.pairs + d.pairs + d.external = 4 := by omega
    let u (j : Fin 4) := v (Fin.cast h4.symm j)
    let role := jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
    let E := jetKernelOneStepInputEnum (fun i => d.degree i + 2)
    let retained (k : Fin 2) := E.symm (firstTreeRoleFibreEnum role .external hn k).val
    d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) ↔
      (u 0).1.1.val % 2 = 0 ∧ (u 1).1.1.val % 2 ≠ 0 ∧
      ∀ k : Fin 2, ((u (Fin.natAdd 2 k)).1.1.val % 2 = 0 ↔
        d.color (retained k).1 (retained k).2 = true) := by
  classical
  intro h4 u role E retained
  let e : Fin (d.pairs + d.pairs + d.external) ≃
      Fin (Fintype.card (JetKernelOneStepInputSlots (fun i => d.degree i + 2))) :=
    firstTreeBalancedRoleEnum role d.balanced
  let w (k : Fin 4) := E.symm (e (Fin.cast h4.symm k))
  have hblack : role (e (Fin.cast h4.symm 0)) = .fastBlack := by
    have hs : Fin.cast h4.symm 0 = Fin.castAdd d.external (Fin.castAdd d.pairs (⟨0, by omega⟩ : Fin d.pairs)) := rfl
    rw [hs]
    exact firstTreeBalancedRoleEnum_black role d.balanced _
  have hwhite : role (e (Fin.cast h4.symm 1)) = .fastWhite := by
    have hs : Fin.cast h4.symm 1 = Fin.castAdd d.external (Fin.natAdd d.pairs (⟨0, by omega⟩ : Fin d.pairs)) := by
      apply Fin.ext
      change 1 = d.pairs + 0
      omega
    rw [hs]
    exact firstTreeBalancedRoleEnum_white role d.balanced _
  have fastColour (k : Fin 4) :
      role (e (Fin.cast h4.symm k)) = .fastBlack → d.color (w k).1 (w k).2 = true := by
    change (if (w k).2 ∈ (d.selection (w k).1).val then FirstTreeFieldRole.external else
      if ((jetKernelOneStepColorRepresentative (d.color (w k).1 (w k).2)).1.val % 2 = 0)
        then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = .fastBlack → _
    cases h : d.color (w k).1 (w k).2 <;> split_ifs <;> simp_all [jetKernelOneStepColorRepresentative]
  have fastColour' (k : Fin 4) :
      role (e (Fin.cast h4.symm k)) = .fastWhite → d.color (w k).1 (w k).2 = false := by
    change (if (w k).2 ∈ (d.selection (w k).1).val then FirstTreeFieldRole.external else
      if ((jetKernelOneStepColorRepresentative (d.color (w k).1 (w k).2)).1.val % 2 = 0)
        then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = .fastWhite → _
    cases h : d.color (w k).1 (w k).2 <;> split_ifs <;> simp_all [jetKernelOneStepColorRepresentative]
  have hex (k : Fin 2) : w (Fin.natAdd 2 k) = retained k := by
    have hs : Fin.cast h4.symm (Fin.natAdd 2 k) =
        Fin.natAdd (d.pairs + d.pairs) (Fin.cast hn.symm k) := by
      apply Fin.ext
      simp [hp, Nat.add_comm]
    dsimp only [w, retained]
    rw [hs]
    congr 1
    have hEnum {N n : ℕ} (a : Fin N → FirstTreeFieldRole) (ha : firstTreeRoleCount a .external = n)
        (k : Fin n) :
        (firstTreeRoleFibreEnum a .external rfl (Fin.cast ha.symm k)).val =
          (firstTreeRoleFibreEnum a .external ha k).val := by
      subst n
      rfl
    change (firstTreeBalancedRoleEnum role d.balanced
      (Fin.natAdd (firstTreeRoleCount role .fastBlack + firstTreeRoleCount role .fastBlack)
        (Fin.cast hn.symm k))) = _
    calc
      _ = (firstTreeRoleFibreEnum role .external rfl (Fin.cast hn.symm k)).val := by
        simp only [firstTreeBalancedRoleEnum, Equiv.trans_apply,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
        rfl
      _ = _ := hEnum role hn k
  let colour (s : JetKernelOneStepInputSlots (fun i => d.degree i + 2)) := d.color s.1 s.2
  let P (k : Fin 4) := (u k).1.1.val % 2 = 0
  let b (k : Fin 4) := colour (w k)
  let c (k : Fin 2) := colour (retained k)
  have hm : d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) ↔
      ∀ k : Fin 4, P k ↔ b k = true := onePairMask_iff_orderedComplete d h4 v
  exact hm.trans (onePairMask_split_roles P b c (fastColour 0 hblack) (fastColour' 1 hwhite)
    (fun k => congrArg colour (hex k)))

/-- The raw part of the two-leg receiving fibre has the exact signed
one-pair coefficient, including its incoming field normalization. -/
theorem printedPreparedPlaquette_normalizedOnePair_lowForm
    (D : InfraredShellData) (a z : ℝ) (i : PrintedPreparedPlaquetteOnePair)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    let B := printedPreparedBareTerm a .plaquette
    let d := i.val.datum
    let h4 : d.pairs + d.pairs + d.external = 4 := by
      rw [(plaquetteOnePair_degrees i).1, (plaquetteOnePair_degrees i).2]
    let row (π : Equiv.Perm (Fin 2)) (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position) :=
      let u (j : Fin 4) := v (Fin.cast h4.symm j)
      (if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
        B.value 4 (fun i => (u i).1) (fun i => (u i).2) * g (u 0) (u 1) else 0) *
        (φ.jetValue (π 0) (u 2).1 (u 2).2 * φ.jetValue (π 1) (u 3).1 (u 3).2)
    (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
      (1 + (z : ℂ))).lowForm 0 φ =
      ((1 + (z : ℂ))⁻¹ / 48) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) * ∑' v, row π v := by
  intro g B d h4 row
  let K := (printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))
  let ζ : ℂ := 1 + (z : ℂ)
  have h : (K.normalize ζ).value 2 = (K.smul ζ⁻¹).value 2 := by
    funext l x
    simp only [JetKernel.normalize, JetKernel.smul]
    norm_num
  have hK : (K.normalize ζ).lowForm 0 φ = ζ⁻¹ * K.lowForm 0 φ := by
    calc
      _ = (K.smul ζ⁻¹).lowForm 0 φ := by simp only [JetKernel.lowForm, Nat.zero_add, h]
      _ = _ := K.lowForm_smul _ _ _
  change (K.normalize ζ).lowForm 0 φ = _
  rw [hK]
  have hraw := printedPreparedTopPlaquette_onePair_lowForm D a i φ hφ
  change K.lowForm 0 φ = (1 / 48 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) * ∑' v, row π v at hraw
  rw [hraw]
  ring

/-- On the seed interval, identifying the actual prepared quadratic
plaquette fibre with the normalized printed sum is exactly the
canonical raw-versus-stencil equality on the same finite addresses. -/
theorem printedPreparedShellOnePlaquetteFibre_quadratic_transport_iff
    (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 → ∀ (q : Probe 1 2),
      let S := printedPreparedShellOneSeed D a z
      let O := printedPreparedTopOutput D a
      let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
      let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      let t := infraredScale D 1
      let φ := preparedParentCellProbe D q
      let K (i : PrintedPreparedPlaquetteOnePair) :=
        (O.term (.inr (.inl (i.val, .plaquette)))).normalize (1 + (z : ℂ))
      let J (i : PrintedPreparedPlaquetteOnePair) :=
        preparedParentPrintedQuadraticStencil D 1
          (fun w => (t : ℂ) * ((K i).localReadout t).nu w) ((K i).localReadout t).slope
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm 0 φ)
        (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) ↔
      (∑ i : PrintedPreparedPlaquetteOnePair, (K i).lowForm 0 φ) =
        ∑ i : PrintedPreparedPlaquetteOnePair, (J i).lowForm 0 φ := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOnePlaquetteFibre_quadratic_hasSum_raw_sub_stencil D
  refine ⟨r, hr, ?_⟩
  intro a z ha hz q S O τ past t φ K J
  have hp := printedPreparedBarePlaquette_preparedQuadratic_chargeSum_zero a z q
  change (∑ γ : Fin 2 → Fin 4, ∑' p : τ.Positions 0,
    torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) = 0 at hp
  rw [hp, mul_zero]
  have h := H a z ha hz q
  change HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
    (S.term i.val).lowForm 0 φ)
    ((∑ i : PrintedPreparedPlaquetteOnePair, (K i).lowForm 0 φ) -
      ∑ i : PrintedPreparedPlaquetteOnePair, (J i).lowForm 0 φ) at h
  constructor
  · intro he
    exact sub_eq_zero.mp (h.unique he)
  · intro he
    simpa only [he, sub_self] using h

/-- Fixing the two retained colours leaves exactly two valid masks.
They correspond to the two choices of the original fast black slot. -/
theorem printedPreparedPlaquette_fixedRetainedMask_card
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2))
    (c : Fin 4 → Bool) :
    Fintype.card {b : JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) S //
      ∀ k ∈ (S 0).val, b.val 0 k = c k} = 2 := by
  classical
  let t := (S 0).val
  let f : Fin 4 ≃ JetKernelOneStepInputSlots (fun _ : Fin 1 => 4) :=
    Equiv.ofBijective (fun k => ⟨0, k⟩) ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, by
      rintro ⟨i, k⟩
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact ⟨k, rfl⟩⟩
  let E := jetKernelOneStepInputEnum (fun _ : Fin 1 => 4)
  let e := f.trans E
  have he (k : Fin 4) : E.symm (e k) = ⟨0, k⟩ := E.symm_apply_apply _
  have hroles (a : Fin 1 → Fin 4 → Bool) (b : Bool) :
      firstTreeRoleCount (jetKernelOneStepInputRole S
        (fun i j => jetKernelOneStepColorRepresentative (a i j)))
        (if b then .fastBlack else .fastWhite) =
        ((Finset.univ \ t).filter fun k => a 0 k = b).card := by
    rw [firstTreeRoleCount, ← Fintype.card_congr e.subtypeEquivOfSubtype, Fintype.card_subtype]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    unfold jetKernelOneStepInputRole
    change (let s := E.symm (e k); (if s.2 ∈ (S s.1).val then FirstTreeFieldRole.external
      else if (jetKernelOneStepColorRepresentative (a s.1 s.2)).1.val % 2 = 0 then .fastBlack
      else .fastWhite) = (if b then .fastBlack else .fastWhite)) ↔ _
    rw [he]
    by_cases hk : k ∈ t <;> cases h : a 0 k <;> cases b <;>
      simp [t, hk, h, jetKernelOneStepColorRepresentative]
  have ht : (Finset.univ \ t).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [(S 0).property]
    rfl
  obtain ⟨p, q, hpq, hpqset⟩ := Finset.card_eq_two.mp ht
  have hp : p ∉ t := (Finset.mem_sdiff.mp (hpqset.symm ▸ Finset.mem_insert_self p {q})).2
  have hq : q ∉ t := (Finset.mem_sdiff.mp (hpqset.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self q))).2
  have hmem (k : Fin 4) (hkp : k ≠ p) (hkq : k ≠ q) : k ∈ t := by
    by_contra hn
    have h : k ∈ Finset.univ \ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
    rw [hpqset] at h
    simp [hkp, hkq] at h
  let F := JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) S
  have hvalid (a : Fin 1 → Fin 4 → Bool) :
      (∃ b : F, b.val = a) ↔ a 0 q = !(a 0 p) := by
    let role := jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (a i j))
    have hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack ↔
        a 0 q = !(a 0 p) := by
      have h₁ : firstTreeRoleCount role .fastWhite = ((Finset.univ \ t).filter fun k => a 0 k = false).card :=
        hroles a false
      have h₂ : firstTreeRoleCount role .fastBlack = ((Finset.univ \ t).filter fun k => a 0 k = true).card :=
        hroles a true
      rw [h₁, h₂, hpqset]
      cases h₁ : a 0 p <;> cases h₂ : a 0 q <;>
        simp [Finset.filter_insert, Finset.filter_singleton, hpq, h₁, h₂]
    constructor
    · rintro ⟨b, rfl⟩
      exact hb.mp b.property.1
    · intro h
      have hext : 2 ≤ firstTreeRoleCount role .external := by
        change 2 ≤ firstTreeRoleCount (jetKernelOneStepInputRole S _) .external
        rw [jetKernelOneStepInputRole_external_count]
        simp
      exact ⟨⟨a, hb.mpr h, hext, fun _ => (show Even (4 : ℕ) by decide)⟩, rfl⟩
  let T := {b : F // ∀ k ∈ t, b.val 0 k = c k}
  let a (δ : Bool) (_ : Fin 1) (k : Fin 4) := if k = p then δ else if k = q then !δ else c k
  have hA (δ : Bool) : ∃ b : F, b.val = a δ := (hvalid _).mpr (by simp [a, hpq.symm])
  let B (δ : Bool) : T := ⟨(hA δ).choose, by
    intro k hk
    rw [(hA δ).choose_spec]
    have hkp : k ≠ p := fun h => hp (h ▸ hk)
    have hkq : k ≠ q := fun h => hq (h ▸ hk)
    simp [a, hkp, hkq]⟩
  have hB (δ : Bool) : (B δ).val.val = a δ := (hA δ).choose_spec
  have hBij : Function.Bijective B := by
    constructor
    · intro δ δ' h
      have h' := congrArg (fun B : T => B.val.val 0 p) h
      simpa [hB, a] using h'
    · intro b
      let δ := b.val.val 0 p
      refine ⟨δ, Subtype.ext (Subtype.ext ?_)⟩
      rw [hB]
      funext i k
      rw [Fin.eq_zero i]
      by_cases hkp : k = p
      · simp [a, hkp, δ]
      · by_cases hkq : k = q
        · have hcolor := (hvalid b.val.val).mp ⟨b.val, rfl⟩
          simp [a, hkq, hpq.symm, δ, hcolor]
        · simp [a, hkp, hkq, b.property k (hmem k hkp hkq)]
  change Fintype.card T = 2
  rw [← Fintype.card_congr (Equiv.ofBijective B hBij), Fintype.card_bool]

/-- Summing the actual canonical masks at one retained selection gives
multiplicity two on each ordered black-white Wick row. The factor counts
the choices of the original fast slots, with the packet labels held fixed. -/
theorem printedPreparedPlaquette_sum_orderedMasks
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => 4) (fun _ => 2))
    (v : Fin 4 → JetLeg × Position) (F : ℂ) :
    let I := JetKernelOneStepColorFiber (fun _ : Fin 1 => 2) (fun _ => 2) S
    let d (b : I) := jetKernelOneStepDatumOfFiber (by decide : 0 < 1) (fun _ => 2) (fun _ => 2) S b
    let h4 (b : I) : (d b).pairs + (d b).pairs + (d b).external = 4 := by
      calc
        _ = ∑ i : Fin 1, ((d b).degree i + 2) := (d b).total_degree.symm
        _ = 4 := by rw [Fin.sum_univ_one]; rfl
    (∑ b : I, if (d b).mask 0 (fun j => (v (Fin.cast (h4 b) (((d b).family.words 0).get j))).1)
      then F else 0) =
      if (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0 then 2 * F else 0 := by
  classical
  intro I d h4
  let role (b : I) := jetKernelOneStepInputRole S
    (fun i k => jetKernelOneStepColorRepresentative (b.val i k))
  have hn (b : I) : (d b).external = 2 := by
    calc
      _ = ∑ i : Fin 1, (d b).retained i := (d b).external_eq
      _ = 2 := by rw [Fin.sum_univ_one]; rfl
  have hp (b : I) : (d b).pairs = 1 := by
    have h := h4 b
    rw [hn b] at h
    omega
  have hi : Nonempty I := by
    have H := printedPreparedPlaquette_fixedRetainedMask_card S (fun _ => false)
    obtain ⟨b⟩ := Fintype.card_pos_iff.mp (by rw [H]; decide)
    exact ⟨b.val⟩
  let b₀ := Classical.choice hi
  let E := jetKernelOneStepInputEnum (fun _ : Fin 1 => 4)
  let R (b : I) (k : Fin 2) := E.symm (firstTreeRoleFibreEnum (role b) .external (hn b) k).val
  have hR (b : I) (k : Fin 2) : R b k = R b₀ k :=
    congrArg E.symm (printedPreparedPlaquette_retainedOrder_eq S b b₀ k)
  let K (k : Fin 2) : Fin 4 := (R b₀ k).2
  have hslot (k : Fin 2) : (⟨0, K k⟩ : JetKernelOneStepInputSlots (fun _ : Fin 1 => 4)) = R b₀ k := by
    have h (s : JetKernelOneStepInputSlots (fun _ : Fin 1 => 4)) :
        (⟨0, s.2⟩ : JetKernelOneStepInputSlots (fun _ : Fin 1 => 4)) = s := by
      obtain ⟨i, j⟩ := s
      have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
    exact h _
  have hsel (k : Fin 2) : K k ∈ (S 0).val := by
    have h := (firstTreeRoleFibreEnum (role b₀) .external (hn b₀) k).property
    have he : E (R b₀ k) = (firstTreeRoleFibreEnum (role b₀) .external (hn b₀) k).val :=
      E.apply_symm_apply _
    rw [← he, ← hslot] at h
    change (let s := E.symm (E ⟨0, K k⟩); (if s.2 ∈ (S s.1).val then FirstTreeFieldRole.external
      else if (jetKernelOneStepColorRepresentative (b₀.val s.1 s.2)).1.val % 2 = 0 then
        .fastBlack else .fastWhite)) = .external at h
    rw [E.symm_apply_apply] at h
    dsimp only at h
    split_ifs at h with hk
    exact hk
  have hInj : Function.Injective K := by
    intro i j hij
    have heq : R b₀ i = R b₀ j := by rw [← hslot, ← hslot, hij]
    exact (firstTreeRoleFibreEnum (role b₀) .external (hn b₀)).injective
      (Subtype.ext (E.symm.injective heq))
  have hsurj (k : Fin 4) (hk : k ∈ (S 0).val) : ∃ i, K i = k := by
    have he : role b₀ (E ⟨0, k⟩) = .external := by
      change (let s := E.symm (E ⟨0, k⟩); (if s.2 ∈ (S s.1).val then FirstTreeFieldRole.external
        else if (jetKernelOneStepColorRepresentative (b₀.val s.1 s.2)).1.val % 2 = 0 then
          .fastBlack else .fastWhite)) = .external
      rw [E.symm_apply_apply]
      exact ite_eq_left hk
    obtain ⟨i, hi⟩ := (firstTreeRoleFibreEnum (role b₀) .external (hn b₀)).surjective ⟨E ⟨0, k⟩, he⟩
    exact ⟨i, by
      have hh : R b₀ i = (⟨0, k⟩ : JetKernelOneStepInputSlots (fun _ : Fin 1 => 4)) := by
        unfold R
        rw [hi, Equiv.symm_apply_apply]
      exact congrArg (fun s : JetKernelOneStepInputSlots (fun _ : Fin 1 => 4) => s.2) hh⟩
  let P (k : Fin 2) := (v (Fin.natAdd 2 k)).1.1.val % 2 = 0
  let c (k : Fin 4) := if k = K 0 then decide (P 0) else decide (P 1)
  have hc (k : Fin 2) : c (K k) = decide (P k) := by
    fin_cases k
    · simp [c]
    · exact ite_eq_right fun h => (by decide : (1 : Fin 2) ≠ 0) (hInj h)
  let fast := (v 0).1.1.val % 2 = 0 ∧ (v 1).1.1.val % 2 ≠ 0
  have hMask (b : I) :
      (d b).mask 0 (fun j => (v (Fin.cast (h4 b) (((d b).family.words 0).get j))).1) ↔
        fast ∧ ∀ k ∈ (S 0).val, b.val 0 k = c k := by
    let V (k : Fin ((d b).pairs + (d b).pairs + (d b).external)) := v (Fin.cast (h4 b) k)
    have H := printedPreparedPlaquette_onePair_orderedMask (d b) (hp b) (hn b) V
    have hb (k : Fin 2) : (d b).color (R b k).1 (R b k).2 = b.val 0 (K k) := by
      rw [hR, ← hslot]
      rfl
    have h' : (d b).mask 0 (fun j => (V (((d b).family.words 0).get j)).1) ↔
        fast ∧ ∀ k : Fin 2, (P k ↔ (d b).color (R b k).1 (R b k).2 = true) := by
      simp only [V, Fin.cast_cast, Fin.cast_eq_self] at H
      simp only [V, P, fast, and_assoc]
      exact H
    rw [h']
    simp_rw [hb]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hh j hj
      obtain ⟨i, rfl⟩ := hsurj j hj
      specialize hh i
      rw [hc]
      cases he : b.val 0 (K i) <;> simp_all
    · intro hh i
      rw [hh _ (hsel i), hc, decide_eq_true_eq]
  simp_rw [hMask]
  change (∑ b : I, if fast ∧ (∀ k ∈ (S 0).val, b.val 0 k = c k) then F else 0) =
    if fast then 2 * F else 0
  by_cases h : fast
  · simp only [h, true_and, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, ← Fintype.card_subtype,
      printedPreparedPlaquette_fixedRetainedMask_card S c]
    simp [two_mul]
  · simp [h]

end TiltedIsing.Impl.Reference.GMT17Printed
