-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticAnchorOrder
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSectorMass
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticRoleSum
import Mathlib.Tactic

/-! # Local marked coefficients in the signed sampled quadratic readout -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The twist phase of an ordered marked word before its positions are collapsed. -/
@[expose] noncomputable def witnessEndpointSampledWordPhase {l : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (L : Fin l → JetLeg) (lift : Fin l → ℤ × ℤ) : ℂ :=
  ∏ i, if (L i).1.val % 2 = 0 then (τ (infraredLabelFlavor (L i).1) (lift i))⁻¹
    else τ (infraredLabelFlavor (L i).1) (lift i)

/-- Sum the phase-weighted coefficient of a marked word over its positions.
The output coefficient is supported at the common anchor and retains the
ordered labels and derivative orders. -/
@[expose] noncomputable def witnessEndpointSampledAnchorCoefficient
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (anchor : Q[Γ])
    (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (p.1.val + 2) → ℤ × ℤ)
    (p : FiniteVolumeBBFSiteWordIndex Γ d) : ℂ :=
  let coords := finiteVolumeBBFSiteWordCoordinates Γ p.1.val
  let y := coords p.2
  if ∀ i, (y i).2 = anchor then
    ∑ x : Fin (p.1.val + 2) → Q[Γ],
      let L i := (y i).1
      let original : FiniteVolumeBBFSiteWordIndex Γ d :=
        ⟨p.1, coords.symm (fun i => (L i, x i))⟩
      mark original * (witnessEndpointSampledWordPhase τ L (lift original))⁻¹
  else 0

private theorem sum_anchorRows {ι : Type*} [Fintype ι] [DecidableEq ι] (root : ι)
    (A B : ι → Type*) [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [DecidableEq (B root)] (anchor : B root) (weight : A root → B root → ℂ)
    (eval : ((i : ι) → A i × B i) → ℂ) :
    let collapse (y : (i : ι) → A i × B i) :=
      (Equiv.piSplitAt root (fun i => A i × B i)).symm (⟨(y root).1, anchor⟩, fun i => y i)
    (∑ y, weight (y root).1 (y root).2 * eval (collapse y)) =
      ∑ y, (if (y root).2 = anchor then ∑ x, weight (y root).1 x else 0) * eval y := by
  intro collapse
  let E := Equiv.piSplitAt root (fun i => A i × B i)
  let split := (Equiv.prodComm ((i : {i // i ≠ root}) → A i × B i) (A root × B root)).trans E.symm
  rw [← split.sum_comp (fun y => weight (y root).1 (y root).2 * eval (collapse y)),
    ← split.sum_comp (fun y => (if (y root).2 = anchor then ∑ x, weight (y root).1 x else 0) * eval y)]
  simp only [Fintype.sum_prod_type, split, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  apply Finset.sum_congr rfl
  intro other _
  apply Finset.sum_congr rfl
  intro a _
  have hroot (b : B root) : E.symm ((a, b), other) root = (a, b) := by
    simp [E, Equiv.piSplitAt]
  have hother (b : B root) (i : {i // i ≠ root}) : E.symm ((a, b), other) i = other i := by
    simp [E, Equiv.piSplitAt, i.property]
  have hcollapse (b : B root) : collapse (E.symm ((a, b), other)) = E.symm ((a, anchor), other) := by
    dsimp only [collapse, E]
    rw [hroot]
    exact congrArg (fun rows => E.symm ((a, anchor), rows)) (funext (hother b))
  simp only [hroot, hcollapse, ← Finset.sum_mul, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem retained_readout_eq_weight_mul
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (probe : JetLeg × Q[Γ] → GeneratorSpace 1)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (root : Fin (r + 1))
    (a : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) :
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx probe c mark root a) =
      (mark (a.1 root) * ∏ i ∈ Finset.univ.erase root, c (a.1 i)) *
        topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx probe
          (fun _ => 1) (fun _ => 1) root a) := by
  unfold witnessEndpointSampledRetainedTerm
  dsimp only
  split_ifs
  · simp
  · simp only [ite_self, Finset.prod_const_one, one_smul, map_smul, smul_eq_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ root), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  · simp only [smul_zero, map_zero, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At each order and retained selection, the
anchor-collapsed part of the signed quadratic readout is the ordinary
retained contraction with the phase-weighted local marked coefficients.
The same identity applies to marked coefficients extracted at any
creation scale. -/
theorem witnessEndpoint_sampledAnchorSelection_eq_local
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (root : Fin (r + 1)) (anchor : Q[Γ]) (t : ℂ)
    (f : Fin (r + 1) → Fin (2 * d))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (p.1.val + 2) → ℤ × ℤ) :
    let word (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) i :
        FiniteVolumeBBFSiteWordIndex Γ d :=
      ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
    (∑ y, witnessEndpointSampledQuadraticAnchorTerm Γ τ p₀ p₁ matrix idx c mark root anchor t f e S
        y (lift (word y root))) =
      ∑ y, topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
        (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
        c (witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift) root
        ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩)) := by
  intro word
  let g i := (f i).val + 2
  let Rows := (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]
  let A i := Fin (g i) → JetLeg
  let B i := Fin (g i) → Q[Γ]
  let E : Rows ≃ ((i : Fin (r + 1)) → A i × B i) :=
    Equiv.piCongrRight fun i => Equiv.arrowProdEquivProdArrow (Fin (g i)) (fun _ => JetLeg) (fun _ => Q[Γ])
  let anchorRow : B root := fun _ => anchor
  let rootWord (L : A root) (x : B root) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨f root, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (fun i => (L i, x i))⟩
  let weight (L : A root) (x : B root) :=
    mark (rootWord L x) * (witnessEndpointSampledWordPhase τ L (lift (rootWord L x)))⁻¹
  let selected (y : Rows) := (finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
    ⟨f, ⟨e, S⟩, y⟩
  let read (y : Rows) :=
    topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
      (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
      (fun _ => 1) (fun _ => 1) root (selected y))
  let ordinary (y : Rows) := ∏ i ∈ Finset.univ.erase root, c (word y i)
  let eval (z : (i : Fin (r + 1)) → A i × B i) := ordinary (E.symm z) * read (E.symm z)
  let localize (z : (i : Fin (r + 1)) → A i × B i) :=
    (Equiv.piSplitAt root (fun i => A i × B i)).symm (⟨(z root).1, anchorRow⟩, fun i => z i)
  have hcollapse (z : (i : Fin (r + 1)) → A i × B i) :
      E.symm (localize z) = fun i j => ((E.symm z i j).1, if i = root then anchor else (E.symm z i j).2) := by
    funext i j
    change ((localize z i).1 j, (localize z i).2 j) =
      ((z i).1 j, if i = root then anchor else (z i).2 j)
    by_cases hi : i = root
    · subst i
      simp [localize, Equiv.piSplitAt, anchorRow]
    · simp [localize, Equiv.piSplitAt, hi]
  have hordinary (z : (i : Fin (r + 1)) → A i × B i) :
      ordinary (E.symm (localize z)) = ordinary (E.symm z) := by
    rw [hcollapse]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [word, ite_eq_right (Finset.ne_of_mem_erase hi), Prod.eta]
  rw [← E.symm.sum_comp, ← E.symm.sum_comp]
  calc
    _ = ∑ z, weight (z root).1 (z root).2 * eval (localize z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [show eval (localize z) = ordinary (E.symm z) * read (E.symm (localize z)) by
        dsimp only [eval]; rw [hordinary]]
      rw [hcollapse]
      unfold witnessEndpointSampledQuadraticAnchorTerm
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ root), ite_eq_left rfl]
      have hprod :
          (∏ i ∈ Finset.univ.erase root, if i = root then mark (word (E.symm z) i)
            else c (word (E.symm z) i)) = ordinary (E.symm z) :=
        Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
      change (mark (word (E.symm z) root) * _) * (_ * _) = _
      rw [hprod]
      change (mark (rootWord (z root).1 (z root).2) * ordinary (E.symm z)) *
        ((witnessEndpointSampledWordPhase τ (z root).1 (lift (rootWord (z root).1 (z root).2)))⁻¹ *
          read _) = _
      dsimp only [weight]
      ring
    _ = ∑ z, (if (z root).2 = anchorRow then ∑ x, weight (z root).1 x else 0) * eval z :=
      by simpa only [localize] using (sum_anchorRows root A B anchorRow weight eval)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      have h := retained_readout_eq_weight_mul Γ matrix idx
        (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l) c
        (witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift) root (selected (E.symm z))
      change _ = topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx _
        c _ root (selected (E.symm z)))
      rw [h]
      have hwords (i : Fin (r + 1)) : (selected (E.symm z)).1 i = word (E.symm z) i := by
        simp only [selected, finiteVolumeBBFSiteWordSelectionEquiv_symm_apply, word]
      simp only [hwords]
      have hcoefficient : witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift
          (word (E.symm z) root) =
          if (z root).2 = anchorRow then ∑ x, weight (z root).1 x else 0 := by
        unfold witnessEndpointSampledAnchorCoefficient
        dsimp only [word]
        simp only [Equiv.apply_symm_apply]
        have ha : (∀ j, (z root).2 j = anchor) ↔ (z root).2 = anchorRow :=
          ⟨fun h => funext h, fun h => congrFun h⟩
        exact if_congr ha rfl rfl
      change _ = (witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift (word (E.symm z) root) *
        ordinary (E.symm z)) * read (E.symm z)
      rw [hcoefficient]
      exact (mul_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The anchor term at a full sampled order is the
signed quadratic readout evaluated on the phase-weighted anchor
coefficient. All retained selections and their original factorial
are used. -/
theorem witnessEndpoint_sampledQuadraticAnchorOrder_eq_local
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (p₀ p₁ : FiniteVolumeBBFGrid Γ)
    (matrix : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (anchor : Q[Γ]) (t : ℂ)
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (p.1.val + 2) → ℤ × ℤ)
    (r : ℕ) :
    witnessEndpointSampledQuadraticAnchorOrder Γ τ p₀ p₁ matrix idx c mark anchor t lift r =
      ((r + 1).factorial : ℂ)⁻¹ * ∑ root : Fin (r + 1), ∑ a,
        topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
          (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
          c (witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift) root a) := by
  unfold witnessEndpointSampledQuadraticAnchorOrder
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro root _
  rw [witnessEndpoint_sampledQuadraticChoices_eq_degreeTwoSum Γ matrix idx idx
    (witnessEndpointSampledPairProbe Γ τ p₀ p₁) c
    (witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift) root t,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [div_eq_mul_inv, mul_comm _ (((r + 1).factorial : ℂ)⁻¹)]
  apply congrArg ((((r + 1).factorial : ℂ)⁻¹) * ·)
  let g i := (f i).val + 2
  let P := Fintype.piFinset (fun i => Finset.range (g i + 1))
  let keep (e : Fin (r + 1) → ℕ) := (∑ i, e i) = 2
  let E : {e // e ∈ P.filter keep} ≃ {e : {e // e ∈ P} // keep e.val} :=
    { toFun := fun e => ⟨⟨e.val, (Finset.mem_filter.mp e.property).1⟩,
        (Finset.mem_filter.mp e.property).2⟩
      invFun := fun e => ⟨e.val.val, Finset.mem_filter.mpr ⟨e.val.property, e.property⟩⟩
      left_inv := fun e => Subtype.ext rfl
      right_inv := fun e => Subtype.ext (Subtype.ext rfl) }
  let term (e : {e // e ∈ P}) :=
    ∑ S : JetKernelOneStepSelections g e.val,
      ∑ y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ],
        topCoefficient 1 (witnessEndpointSampledRetainedTerm Γ matrix idx idx
          (fun l => t • witnessEndpointSampledPairProbe Γ τ p₀ p₁ l)
          c (witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift) root
          ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩))
  calc
    _ = ∑ e : {e // e ∈ P.filter keep}, term (E e).val := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro S _
      exact witnessEndpoint_sampledAnchorSelection_eq_local Γ τ p₀ p₁ matrix idx c mark
        root anchor t f (E e).val S lift
    _ = ∑ e : {e : {e // e ∈ P} // keep e.val}, term e.val :=
      E.sum_comp (fun e => term e.val)
    _ = ∑ e : {e // e ∈ P}, if keep e.val then term e else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun e => by simp) term).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      split_ifs
      · apply Finset.sum_congr rfl
        intro S _
        exact (Fintype.sum_fiberwise
          (fun (y : (i : Fin (r + 1)) → Fin (g i) → JetLeg × Q[Γ]) i k =>
            decide ((y i k).1.1.val % 2 = 0)) _).symm
      · rfl

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Extracting the local phase-weighted coefficient
commutes with summing creation scales and with the degree-dependent
field-normalization factors accumulated by a pairless carry. -/
theorem witnessEndpoint_sampledAnchorCoefficient_sum_mul
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (anchor : Q[Γ])
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (p.1.val + 2) → ℤ × ℤ)
    {K : Type*} (scales : Finset K) (field : K → Fin (2 * d) → ℂ)
    (born : K → FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (p : FiniteVolumeBBFSiteWordIndex Γ d) :
    witnessEndpointSampledAnchorCoefficient Γ τ anchor
        (fun w => ∑ k ∈ scales, field k w.1 * born k w) lift p =
      ∑ k ∈ scales, field k p.1 * witnessEndpointSampledAnchorCoefficient Γ τ anchor (born k) lift p := by
  unfold witnessEndpointSampledAnchorCoefficient
  dsimp only
  split_ifs
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  · simp only [mul_zero, Finset.sum_const_zero]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Extracting the local
coefficient is contractive in the sampled anchored norm. Moving all
slots to the anchor preserves the derivative and degree weights. The
unit phases and the spatial weight pay for the complete position sum. -/
theorem witnessEndpoint_sampledAnchorCoefficient_anchoredMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (anchor : Q[Γ]) (κ ρ s : ℝ) (hκ : 0 ≤ κ)
    (mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ)
    (lift : (p : FiniteVolumeBBFSiteWordIndex Γ d) → Fin (p.1.val + 2) → ℤ × ℤ) :
    let W (p : FiniteVolumeBBFSiteWordIndex Γ d) :=
      witnessEndpointSampledRetainedAnchorWeight Γ κ ρ s anchor (p.1.val + 2)
        (finiteVolumeBBFSiteWordCoordinates Γ p.1.val p.2)
    (∑ p, W p * ‖witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift p‖) ≤
      ∑ p, W p * ‖mark p‖ := by
  intro W
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro f _
  let g := f.val + 2
  let coords := finiteVolumeBBFSiteWordCoordinates Γ f.val
  let split := coords.trans
    (Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => JetLeg) (fun _ => Q[Γ]))
  let p (L : Fin g → JetLeg) (x : Fin g → Q[Γ]) : FiniteVolumeBBFSiteWordIndex Γ d :=
    ⟨f, coords.symm (fun i => (L i, x i))⟩
  rw [← split.symm.sum_comp (fun y => W ⟨f, y⟩ *
      ‖witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift ⟨f, y⟩‖),
    ← split.symm.sum_comp (fun y => W ⟨f, y⟩ * ‖mark ⟨f, y⟩‖)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro L _
  let a : Fin g → Q[Γ] := fun _ => anchor
  let phase x := (witnessEndpointSampledWordPhase τ L (lift (p L x)))⁻¹
  have hp (x : Fin g → Q[Γ]) : ‖phase x‖ = 1 := by
    unfold phase witnessEndpointSampledWordPhase
    rw [norm_inv, norm_prod]
    have hfactor (i : Fin g) :
        ‖if (L i).1.val % 2 = 0 then (τ (infraredLabelFlavor (L i).1) (lift (p L x) i))⁻¹
          else τ (infraredLabelFlavor (L i).1) (lift (p L x) i)‖ = 1 := by
      split_ifs <;> simp only [norm_inv, hτ, inv_one]
    simp only [hfactor, Finset.prod_const_one, inv_one]
  have hlocal (x : Fin g → Q[Γ]) :
      witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift (p L x) =
        if x = a then ∑ y, mark (p L y) * phase y else 0 := by
    unfold witnessEndpointSampledAnchorCoefficient
    dsimp only [p, coords]
    simp only [Equiv.apply_symm_apply]
    have h : (∀ i, x i = anchor) ↔ x = a := ⟨fun h => funext h, fun h => congrFun h⟩
    exact if_congr h rfl rfl
  have hd0 : finiteVolumeJetDistance Γ (0 : Q[Γ]) = 0 := by
    refine le_antisymm ?_ (finiteVolumeJetDistance_nonneg _ _)
    simpa [rgIntegerDisplacement] using finiteVolumeJetDistance_le_lift Γ (0 : ℤ × ℤ)
  have ha : Fin.cons anchor a = fun _ : Fin (g + 1) => anchor := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hW (x : Fin g → Q[Γ]) : W (p L a) ≤ W (p L x) := by
    dsimp only [W, p, coords]
    simp only [Equiv.apply_symm_apply, witnessEndpointSampledRetainedAnchorWeight,
      finiteVolumeJetBBFPositionWeight, ha]
    have hdiam : finiteVolumeJetDiameter Γ (fun _ : Fin (g + 1) => anchor) = 0 := by
      simp [finiteVolumeJetDiameter, hd0]
    rw [hdiam, mul_zero, Real.sqrt_zero, mul_zero, Real.exp_zero]
    gcongr
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hW₀ : 0 ≤ W (p L a) := by
    unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.exp_pos _).le) (norm_nonneg _)
  change (∑ x, W (p L x) * ‖witnessEndpointSampledAnchorCoefficient Γ τ anchor mark lift (p L x)‖) ≤
    ∑ x, W (p L x) * ‖mark (p L x)‖
  simp only [hlocal, apply_ite norm, norm_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  calc
    _ ≤ W (p L a) * ∑ x, ‖mark (p L x) * phase x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW₀
    _ = ∑ x, W (p L a) * ‖mark (p L x)‖ := by simp only [Finset.mul_sum, norm_mul, hp, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hW x) (norm_nonneg _)

end TiltedIsing.Impl.Transfer
