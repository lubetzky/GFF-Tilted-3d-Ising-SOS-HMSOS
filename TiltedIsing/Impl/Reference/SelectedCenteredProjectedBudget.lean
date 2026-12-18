-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementCount
import TiltedIsing.Impl.RG.JetKernelOneStepHistoryWickCount
import Mathlib.Tactic

/-! # Summing the signed planar projected histories of the centered atom -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

/-- A retained subset can be labelled bijectively in its own degree. -/
theorem centeredProjected_placement_exists
    {b : ℕ} {f : Fin b → ℕ} (K : ∀ i, Finset (Fin (f i))) :
    Nonempty {k : (∀ i, Fin (f i) → Option (Fin (∑ i, (K i).card))) //
      referenceUV_hasUniquePlacementLabels k ∧ referenceUV_placedSlots k = K} := by
  classical
  apply (referenceUV_fixedPlacementEquiv K).nonempty_congr.mpr
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp [Fintype.card_sigma]

/-- The pinned plane coefficient for one signed connected history.
The outgoing wedge is written in an ordered basis so its coordinate
is one, and the position map carries all retained slots. -/
@[expose] noncomputable def nativeCenteredProjectedHistoryCoefficient
    (P : GMT20Parameters) (c : ℝ) (z : ℂ)
    {r q n t : ℕ} {J : Fin (r+1) → Type*} [Nonempty (Fin t)]
    (root : Fin (r+1)) (label : Fin 2 ≃ J root)
    (S : Finset (ForestPair (Fin (r+1))))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ↪ Σ i, J i)
    (χ ψ : Fin q → ℤˣ) (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (H : ContractionHistory q S.toList.length)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (U : ∀ i, VectorMeasure (J i → ℝ × ℝ) ℂ) :
    VectorMeasure (Fin t → ℝ × ℝ) ℂ := by
  classical
  let X := ∀ i, J i → ℝ × ℝ
  let Y := Fin (r+1) → ℝ × ℝ
  let pos : Fin 2 → ℝ × ℝ := ![x.1,x.2]
  let p (v : J root → ℝ × ℝ) (b : X × Y) (k : Σ i, J i) :=
    (if h : k.1 = root then v (h ▸ k.2) else b.1 k.1 k.2) + b.2 k.1
  let out (o : Fin t) := pick (.inr (.inr o))
  let anchor : Fin t := ⟨0, Nat.zero_lt_of_lt ((Classical.choice inferInstance : Fin t).isLt)⟩
  let keep v (b : X × Y) (o : Fin t) := p v b (out o) - p v b (out anchor)
  let u : Finset (Fin (2*n)) :=
    Finset.univ.map ⟨Fin.castLE (by omega : n ≤ 2*n), Fin.castLE_injective _⟩
  have hu : u.card = n := by simp [u]
  let e := fun i : Fin n => Pi.basisFun ℂ (Fin (2*n)) (u.orderEmbOfFin hu i)
  let D v (b : X × Y) := referenceUV_markedDensity A id id e
    (absorbedPlanarShellCovariance P c 0 z (fun k => (χ k, p v b (pick (.inl k))))
      (fun k => (ψ k, p v b (pick (.inr (.inl k)))))) u S H
  let η := referenceUV_coefficientProduct U
  let m := referencePlanar_pinnedPi root
  exact pinnedHistoryPushforward η m (D (pos ∘ label.symm)) (keep (pos ∘ label.symm)) -
    pinnedHistoryPushforward η m (D 0) (keep 0)

/-- The variation of a genuine centered planar history, tested against
the outgoing Steiner weight. The single derivative pays the
displacement of the source before the absolute value. -/
private theorem nativeCenteredProjectedHistoryCoefficient_mass_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q n t : ℕ} (hr : 0 < r) {J : Fin (r+1) → Type*}
        [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [Nonempty (Fin t)]
        (root : Fin (r+1)) (label : Fin 2 ≃ J root)
        (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
        (pick : Fin q ⊕ (Fin q ⊕ Fin t) ↪ Σ i, J i) (χ ψ : Fin q → ℤˣ)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (hb : A.blackVertex = fun k => (pick (.inl k)).1)
        (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
        (H : JetKernelOneStepCompatibleHistories S.toList A.blackVertex A.whiteVertex)
        (x : (ℝ × ℝ) × (ℝ × ℝ))
        (U : ∀ i, VectorMeasure (J i → ℝ × ℝ) ℂ) [∀ i, IsFiniteMeasure (U i).variation],
        (U root).variation Set.univ ≤ 1 →
        let M (k : Fin (r+1)) :=
          ∫⁻ v, ENNReal.ofReal (referenceUV_steinerTupleWeight κ v) ∂(U k).variation
        let ν := nativeCenteredProjectedHistoryCoefficient P c z root label S pick χ ψ A H.val x U
        (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ y) ∂ν.variation) ≤
          ((∏ k ∈ Finset.univ.erase root, M k) *
            (continuumSourceJetWeight κ 1 x * ENNReal.ofReal (‖x.1‖ + ‖x.2‖))) *
          (ENNReal.ofReal B ^ r * ENNReal.ofReal ((192*c / (Real.pi^2 * P.sqrtDisc))^(q-r))) := by
  classical
  obtain ⟨B,κ₀,hB,hκ₀,H⟩ := absorbedPlanarShell_centeredProjectedHistory_measure P hc
  refine ⟨B,κ₀,hB,hκ₀,?_⟩
  intro z hz κ hκ hk r q n t hr J _ _ _ root label S hS pick χ ψ A hb hw h x U _ hU M ν
  let u : Finset (Fin (2*n)) :=
    Finset.univ.map ⟨Fin.castLE (by omega : n ≤ 2*n), Fin.castLE_injective _⟩
  have hu : u.card = n := by simp [u]
  let e := fun i : Fin n => Pi.basisFun ℂ (Fin (2*n)) (u.orderEmbOfFin hu i)
  have he : (monomialBasis n).coord u (ExteriorAlgebra.ιMulti ℂ n e) = 1 := by
    have hw : monomialBasis n u = ExteriorAlgebra.ιMulti ℂ n e := by
      change (Pi.basisFun ℂ (Fin (2*n))).ExteriorAlgebra u = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2*n))) hu,
        ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    rw [← hw, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  obtain ⟨_, hmass⟩ := H 0 z hz κ hκ hk hr root label S hS pick χ ψ A hb hw h
    (⟨0, Nat.zero_lt_of_lt ((Classical.choice inferInstance : Fin t).isLt)⟩ : Fin t) e u x U hU
  change _ ≤ _ at hmass
  simp only [pow_zero, inv_one, one_smul, div_one, mul_one, he, norm_one] at hmass
  refine (show (∫⁻ y, _ ∂ν.variation) ≤ _ from hmass).trans_eq ?_
  have hpow : ENNReal.ofReal B * ENNReal.ofReal B ^ (r-1) = ENNReal.ofReal B ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [hpow, ENNReal.ofReal_mul (by positivity : 0 ≤ ‖x.1‖ + ‖x.2‖)]
  dsimp only [M]
  ac_rfl

/-- The balanced occurrence enumeration, with retained slots in Wick order. -/
@[expose] noncomputable def centeredProjectedWickSlot
    {b t : ℕ} {f : Fin b → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    Fin q ⊕ (Fin q ⊕ Fin n) ≃ JetKernelOneStepInputSlots f := by
  intro R q n
  let en : (Fin q ⊕ Fin q) ⊕ Fin n ≃ Fin (q+q+n) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin n))).trans finSumFinEquiv
  exact ((Equiv.sumAssoc (Fin q) (Fin q) (Fin n)).symm.trans en).trans
    ((firstTreeBalancedRoleEnum R hb).trans (jetKernelOneStepInputEnum f).symm)

/-- Total weighted variation for the compatible histories on one
balanced retained placement. -/
@[expose] noncomputable def nativeCenteredProjectedBalancedMass
    (P : GMT20Parameters) (c : ℝ) (z : ℂ) (κ : ℝ)
    {r q n t : ℕ} {J : Fin (r+1) → Type*} [Nonempty (Fin t)]
    (root : Fin (r+1)) (label : Fin 2 ≃ J root)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ↪ Σ i, J i)
    (χ ψ : Fin q → ℤˣ) (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (U : ∀ i, VectorMeasure (J i → ℝ × ℝ) ℂ) : ℝ≥0∞ :=
  ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
    ∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ y)
      ∂(nativeCenteredProjectedHistoryCoefficient P c z root label H.1.val pick χ ψ A H.2.val x U).variation

/-- One retained subset contributes its signed centered histories once.
The ordinary blocks keep their ordered colors and their separate
weighted variation masses. -/
@[expose] noncomputable def nativeCenteredProjectedSubsetMass
    (P : GMT20Parameters) (c : ℝ) (z : ℂ) (κ : ℝ)
    {r : ℕ} {f : Fin (r+1) → ℕ} (root : Fin (r+1)) (label : Fin 2 ≃ Fin (f root))
    (β : ∀ i, Fin (f i) → Bool × Bool) (x : (ℝ × ℝ) × (ℝ × ℝ))
    (U : ∀ i, VectorMeasure (Fin (f i) → ℝ × ℝ) ℂ)
    (K : ∀ i, Finset (Fin (f i))) : ℝ≥0∞ := by
  classical
  let t := ∑ i, (K i).card
  exact if ht : 0 < t then
    letI : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
    let k := Classical.choice (centeredProjected_placement_exists K)
    let role := referenceUV_torusPlacedRole β k.val
    if hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      let q := firstTreeRoleCount role .fastBlack
      let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := centeredProjectedWickSlot β k.val hb
      letI retainedNonempty : Nonempty (Fin (firstTreeRoleCount role .external)) :=
        (nativeCenteredExternalLabels β k.val k.property.1).nonempty_congr.mpr inferInstance
      let χ (l : Fin q) : ℤˣ := if (β (pick (.inl l)).1 (pick (.inl l)).2).1 then 1 else -1
      let ψ (l : Fin q) : ℤˣ := if (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1 then 1 else -1
      nativeCenteredProjectedBalancedMass P c z κ root label pick.toEmbedding χ ψ A x U
    else 0
  else 0

private theorem centeredProjected_sum_historyBounds
    {r q : ℕ} (b w : Fin q → Fin (r+1)) (capacity : Fin (r+1) → ℕ)
    (hcapacity : ∀ i, Nat.card {l : Fin q ⊕ Fin q // Sum.elim b w l = i} = capacity i)
    (f : JetKernelOneStepWickHistories b w → ℝ≥0∞)
    (D E : ℝ≥0∞) (hf : ∀ h, f h ≤ D * E) :
    (∑ h, f h) ≤ D * ((Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ≥0∞) * E) := by
  classical
  have hcount := jetKernelOneStep_wick_histories_card_le b w
  rw [show (fun i => Nat.card {l : Fin q ⊕ Fin q // Sum.elim b w l = i}) = capacity from
    funext hcapacity] at hcount
  calc
    _ ≤ ∑ _h : JetKernelOneStepWickHistories b w, D * E := Finset.sum_le_sum fun h _ => hf h
    _ = D * ((Nat.card (JetKernelOneStepWickHistories b w) : ℝ≥0∞) * E) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hcount) le_rfl)

private theorem nativeCenteredProjectedBalancedMass_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q n t : ℕ} (hr : 0 < r) {J : Fin (r+1) → Type*}
        [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [Nonempty (Fin t)]
        (root : Fin (r+1)) (label : Fin 2 ≃ J root)
        (pick : Fin q ⊕ (Fin q ⊕ Fin t) ↪ Σ i, J i) (χ ψ : Fin q → ℤˣ)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (hb : A.blackVertex = fun k => (pick (.inl k)).1)
        (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
        (capacity : Fin (r+1) → ℕ)
        (hcap : ∀ i, Nat.card {l : Fin q ⊕ Fin q // Sum.elim A.blackVertex A.whiteVertex l = i} = capacity i)
        (x : (ℝ × ℝ) × (ℝ × ℝ))
        (U : ∀ i, VectorMeasure (J i → ℝ × ℝ) ℂ) [∀ i, IsFiniteMeasure (U i).variation],
        (U root).variation Set.univ ≤ 1 →
        let M (k : Fin (r+1)) :=
          ∫⁻ v, ENNReal.ofReal (referenceUV_steinerTupleWeight κ v) ∂(U k).variation
        nativeCenteredProjectedBalancedMass P c z κ root label pick χ ψ A x U ≤
          ((∏ k ∈ Finset.univ.erase root, M k) *
            (continuumSourceJetWeight κ 1 x * ENNReal.ofReal (‖x.1‖ + ‖x.2‖))) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ≥0∞) *
            (ENNReal.ofReal B ^ r * ENNReal.ofReal (Γ^(q-r)))) := by
  classical
  obtain ⟨B,κ₀,hB,hκ₀,H⟩ := nativeCenteredProjectedHistoryCoefficient_mass_le P hc
  let γ := 192*c / (Real.pi^2 * P.sqrtDisc)
  let Γ := max 1 γ
  refine ⟨B,Γ,κ₀,hB,le_max_left _ _,hκ₀,?_⟩
  intro z hz κ hκ hk r q n t hr J _ _ _ root label pick χ ψ A hb hw capacity hcap x U _ hU M
  let D := (∏ k ∈ Finset.univ.erase root, M k) *
    (continuumSourceJetWeight κ 1 x * ENNReal.ofReal (‖x.1‖ + ‖x.2‖))
  let Ξ := ENNReal.ofReal B ^ r * ENNReal.ofReal (Γ^(q-r))
  unfold nativeCenteredProjectedBalancedMass
  refine centeredProjected_sum_historyBounds A.blackVertex A.whiteVertex capacity hcap _ D Ξ ?_
  intro h
  have hsingle := H z hz κ hκ hk (r := r) (q := q) (n := n) (t := t) hr (J := J)
    root label h.1.val h.1.property pick χ ψ A hb hw h.2 x U hU
  refine hsingle.trans ?_
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity [P.sqrtDisc_pos]
  have hpow : γ^(q-r) ≤ Γ^(q-r) := pow_le_pow_left₀ hγ (le_max_right _ _) _
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hpow))

/-- The complete positive-degree projected mass for a tuple of incoming
blocks includes every balanced retained subset and every connected
history. The branching bound keeps the same ordinary factorial as the
rooted cumulant series. -/
theorem nativeCenteredProjectedSubsetMass_sum_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r : ℕ} (hr : 0 < r) (f : Fin (r+1) → ℕ) [∀ i, Nonempty (Fin (f i))]
        (root : Fin (r+1)) (label : Fin 2 ≃ Fin (f root))
        (β : ∀ i, Fin (f i) → Bool × Bool) (x : (ℝ × ℝ) × (ℝ × ℝ))
        (U : ∀ i, VectorMeasure (Fin (f i) → ℝ × ℝ) ℂ) [∀ i, IsFiniteMeasure (U i).variation],
        (U root).variation Set.univ ≤ 1 →
        ∀ a A : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        let M (k : Fin (r+1)) :=
          ∫⁻ v, ENNReal.ofReal (referenceUV_steinerTupleWeight κ v) ∂(U k).variation
        (∑ K : (∀ i, Finset (Fin (f i))), ENNReal.ofReal (a^(∑ i, (K i).card)) *
            nativeCenteredProjectedSubsetMass P c z κ root label β x U K) ≤
          (continuumSourceJetWeight κ 1 x * ENNReal.ofReal (‖x.1‖ + ‖x.2‖)) *
          ((∏ k ∈ Finset.univ.erase root, M k) *
            ENNReal.ofReal (((r+1-2).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ i, f i))) := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := nativeCenteredProjectedBalancedMass_le P hc
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro z hz κ hκ hk r hr f _ root label β x U _ hU a A ha hA M
  let D := (∏ k ∈ Finset.univ.erase root, M k) *
    (continuumSourceJetWeight κ 1 x * ENNReal.ofReal (‖x.1‖ + ‖x.2‖))
  let F (K : ∀ i, Finset (Fin (f i))) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (K i).card)) : ℝ≥0∞) *
      ENNReal.ofReal B ^ r *
        ENNReal.ofReal (Γ^((∑ i, (f i - (K i).card))/2 - r))
  have hK (K : ∀ i, Finset (Fin (f i))) :
      nativeCenteredProjectedSubsetMass P c z κ root label β x U K ≤ D * F K := by
    unfold nativeCenteredProjectedSubsetMass
    dsimp only
    split_ifs with hpos hb
    · let t := ∑ i, (K i).card
      letI : Nonempty (Fin t) := ⟨⟨0,hpos⟩⟩
      let k := Classical.choice (centeredProjected_placement_exists K)
      let role := referenceUV_torusPlacedRole β k.val
      let q := firstTreeRoleCount role .fastBlack
      let G := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
      let pick := centeredProjectedWickSlot β k.val hb
      letI retainedNonempty : Nonempty (Fin (firstTreeRoleCount role .external)) :=
        (nativeCenteredExternalLabels β k.val k.property.1).nonempty_congr.mpr inferInstance
      let χ (l : Fin q) : ℤˣ := if (β (pick (.inl l)).1 (pick (.inl l)).2).1 then 1 else -1
      let ψ (l : Fin q) : ℤˣ := if (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1 then 1 else -1
      have hblack : G.blackVertex = fun i => (pick (.inl i)).1 := by rfl
      have hwhite : G.whiteVertex = fun i => (pick (.inr (.inl i))).1 := by rfl
      have hcapacity (i : Fin (r+1)) :
          Nat.card {l : Fin q ⊕ Fin q // Sum.elim G.blackVertex G.whiteVertex l = i} =
            f i - (K i).card := by
        rw [← k.property.2]
        exact referenceUV_torusPlaced_capacity β k.val hb i
      have hq : (∑ i, (f i - (K i).card))/2 = q := by
        rw [← k.property.2, referenceUV_torusPlaced_sum_capacity β k.val hb]
        dsimp only [q, role]
        omega
      have h := H z hz κ hκ hk (r := r) (q := q) hr (J := fun i => Fin (f i)) root label
        pick.toEmbedding χ ψ G hblack hwhite (fun i => f i - (K i).card) hcapacity x U hU
      change nativeCenteredProjectedBalancedMass P c z κ root label pick.toEmbedding χ ψ G x U ≤ _
      refine h.trans_eq ?_
      simp only [D, F, M, hq, mul_assoc]
    all_goals exact zero_le
  calc
    _ ≤ ∑ K : (∀ i, Finset (Fin (f i))), ENNReal.ofReal (a^(∑ i,(K i).card)) * (D * F K) :=
      Finset.sum_le_sum fun K _ => mul_le_mul' le_rfl (hK K)
    _ = D * ∑ K : (∀ i, Finset (Fin (f i))), ENNReal.ofReal (a^(∑ i,(K i).card)) * F K := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
    _ ≤ D * ENNReal.ofReal (((r+1-2).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ i, f i)) := by
      apply mul_le_mul' le_rfl
      simpa only [F, mul_assoc, Nat.add_sub_cancel] using
        referenceUV_torusShell_retainedSelectionReserve_sharp (by omega : 2 ≤ r+1) f Γ B a A
          hΓ hB.le ha hA
    _ = _ := by dsimp only [D]; ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
