-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Assemble the signed finite shell logarithm over selections -/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ
local notation "Ret[" f "]" => {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 2 + 1))}

private theorem sum_colorFiber {r : ℕ} (f e : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => f i + 2) e)
    {E : Type*} [AddCommMonoid E] (F : ((i : Fin r) → Fin (f i + 2) → Bool) → E)
    (hz : ∀ b, (¬ ∃ c : JetKernelOneStepColorFiber f e S, c.val = b) → F b = 0) :
    (∑ b, F b) = ∑ b : JetKernelOneStepColorFiber f e S, F b.val := by
  let inj : JetKernelOneStepColorFiber f e S ↪ ((i : Fin r) → Fin (f i + 2) → Bool) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  change (∑ b, F b) = ∑ b, F (inj b)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply hz b
  rintro ⟨c, rfl⟩
  exact hb (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩)

/-- The signed polynomial attached to one color, selection and coordinate assignment. -/
@[expose] noncomputable def finiteVolumeBBFSelectionPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace d)
    (f : Fin (r + 1) → ℕ) (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    {e : Fin (r + 1) → ℕ} (S : JetKernelOneStepSelections (fun i => f i + 2) e)
    (color : (i : Fin (r + 1)) → Fin (f i + 2) → Bool)
    (y : (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × Q[Γ]) : Algebra d :=
  let slot := jetKernelOneStepInputEnum (fun i => f i + 2)
  let coord := fun k => y (slot.symm k).1 (slot.symm k).2
  let role := jetKernelOneStepInputRole S
    (fun i j => jetKernelOneStepColorRepresentative (color i j))
  (((r + 1).factorial : ℂ)⁻¹ * ∏ i, ((f i + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (f i) (color i)
        (fun j => (y i j).1) (fun j => (y i j).2)) •
    if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i + 2))
        role h (b ∘ coord) (w ∘ coord) (v ∘ coord)
    else 0

set_option backward.isDefEq.respectTransparency false in
/-- At fixed input degrees, the signed choice sum is the chart part
plus a scalar multiple of the unit from the empty retained wedge. -/
theorem finiteVolumeBBF_sum_selectionPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹) {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (f : Fin (r + 1) → ℕ) (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (hu : ∀ i k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s (u i) k α x = 0)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) :
    let v := fun l : JetLeg × Q[Γ] => t • finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2
    let F := fun (e : Ret[f]) (S : JetKernelOneStepSelections (fun i => f i + 2) e.val) color =>
      ∑ y, finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v f u S color y
    let vacuum := ∑ e : Ret[f], if (∑ i, e.val i) = 0 then
      ∑ S, ∑ color, grassmannScalarPart d (F e S color) else 0
    (∑ e : Ret[f], ∑ S, ∑ color, F e S color) =
      (∑ i : Σ (e : Ret[f]) (S : JetKernelOneStepSelections (fun i => f i + 2) e.val),
          JetKernelOneStepColorFiber f e.val S,
        (jetKernelOneStepDatumOfFiber (by omega) f i.1.val i.2.1 i.2.2).quotientPhysicalPolynomial
          Γ τ κ ρ s ζ (fun l z => C (b l) (w z)) u ψ) + vacuum • (1 : Algebra d) := by
  intro v F vacuum
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, vacuum, Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hcolor (S : JetKernelOneStepSelections (fun i => f i + 2) e.val)
      (color : JetKernelOneStepColorFiber f e.val S) :
      F e S color.val =
        (jetKernelOneStepDatumOfFiber (by omega) f e.val S color).quotientPhysicalPolynomial
          Γ τ κ ρ s ζ (fun l z => C (b l) (w z)) u ψ := by
    rw [JetKernelOneStepColorDatum.quotientPhysicalPolynomial_eq_choiceSum _ Γ τ κ ρ s ζ t ht]
    dsimp only [F, finiteVolumeBBFSelectionPolynomial, jetKernelOneStepDatumOfFiber]
    simp only [dite_eq_left color.property.1, Finset.smul_sum, smul_smul]
    rfl
  by_cases he : (∑ i, e.val i) = 0
  · simp only [ite_eq_left he, Finset.sum_smul, ← Finset.sum_add_distrib]
    have hnone (S : JetKernelOneStepSelections (fun i => f i + 2) e.val) :
        IsEmpty (JetKernelOneStepColorFiber f e.val S) := ⟨fun color => by
      have hh := color.property.2.1
      rw [jetKernelOneStepInputRole_external_count, he] at hh
      omega⟩
    apply Finset.sum_congr rfl
    intro S _
    haveI := hnone S
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    apply Finset.sum_congr rfl
    intro color _
    let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (color i j))
    have hf : firstTreeRoleCount role .external = 0 := by
      rw [show firstTreeRoleCount role .external = ∑ i, e.val i from
        jetKernelOneStepInputRole_external_count S _, he]
    have hscalar (y : (i : Fin (r + 1)) → Fin (f i + 2) → JetLeg × Q[Γ]) :
        finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v f u S color y =
          grassmannScalarPart d (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v f u S color y) • 1 := by
      dsimp only [finiteVolumeBBFSelectionPolynomial]
      by_cases h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      · have hc := h
        dsimp only [role] at hc
        rw [dite_eq_left hc]
        simp only [map_smul, smul_eq_mul, ← smul_smul]
        conv_lhs => rw [finiteVolumeBBFChoicePolynomial_eq_vacuum C _ _ hc _ _ _ hf]
      · dsimp only [role] at h
        simp [h]
    simp only [F, map_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun y _ => hscalar y
  · simp only [ite_eq_right he, zero_smul, add_zero]
    apply Finset.sum_congr rfl
    intro S _
    rw [sum_colorFiber f e.val S (F e S)]
    · exact Finset.sum_congr rfl fun color _ => hcolor S color
    · intro color hbad
      let role := jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (color i j))
      by_cases hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      · have hodd : ¬ ∀ i, Even (f i + 2) := fun hEven =>
          (finiteVolumeBBF_balancedColor_vacuum_or_chart f e.val S color hEven hbal).elim he hbad
        push Not at hodd
        obtain ⟨i, hi⟩ := hodd
        apply Finset.sum_eq_zero
        intro y _
        have hnon : ¬ InfraredBalancedLabels (fun j => (y i j).1.1) := by
          intro hb
          obtain ⟨k, hk⟩ := infraredBalancedLabels_even _ hb
          exact hi ⟨k, by omega⟩
        have hinput : finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (f i) (color i)
            (fun j => (y i j).1) (fun j => (y i j).2) = 0 := by
          simp [finiteVolumeBBFPhysicalInput, hu i _ _ hnon]
        dsimp only [finiteVolumeBBFSelectionPolynomial]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hinput, mul_zero]), mul_zero, zero_smul]
      · dsimp only [role] at hbal
        simp [F, finiteVolumeBBFSelectionPolynomial, hbal]

private theorem siteSelectionTerm_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (v : JetLeg × Q[Γ] → GeneratorSpace d) (u : FiniteVolumeJetChart Γ)
    (f : Fin (r + 1) → Fin (2 * d)) (e : Ret[fun i => (f i).val])
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (color : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool)
    (y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ])
    (hcolor : (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color) :
    finiteVolumeBBFSiteSelectionTerm Γ τ (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))
      (finiteVolumeJetChartDecode Γ κ ρ s u) C b w v
      ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩) =
      finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v (fun i => (f i).val)
        (fun _ => u) S color y := by
  let p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d :=
    fun i => ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩
  rw [finiteVolumeBBFSiteWordSelectionEquiv_symm_apply]
  change finiteVolumeBBFSiteSelectionTerm Γ τ (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))
      (finiteVolumeJetChartDecode Γ κ ρ s u) C b w v ⟨p, fun i => (S i).val⟩ = _
  let y' (i : Fin (r + 1)) := finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2
  have hp (i : Fin (r + 1)) : y' i = y i :=
    (finiteVolumeBBFSiteWordCoordinates Γ _).apply_symm_apply _
  have hc (i : Fin (r + 1)) :
      finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u)
        (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) (p i) =
        (((f i).val + 2).factorial : ℂ)⁻¹ *
          finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i).val (color i)
            (fun j => (y i j).1) (fun j => (y i j).2) := by
    have hh := finiteVolumeBBFSiteWordCoefficient_eq_physicalInput Γ τ κ ρ s u (p i)
    change _ = _ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i).val
      (fun j => decide (((y' i) j).1.1.val % 2 = 0))
      (fun j => ((y' i) j).1) (fun j => ((y' i) j).2) at hh
    rw [hp, congrFun hcolor i] at hh
    exact hh
  dsimp only [finiteVolumeBBFSiteSelectionTerm, finiteVolumeBBFSelectionPolynomial]
  simp only [hc]
  -- Rewrite coordinates before the role since its enumerator depends on balance.
  simp only [show ∀ i j, finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2 j = y i j
    from fun i j => congrFun (hp i) j]
  have hr := finiteVolumeBBF_choiceRole_eq_inputRole S (fun i j => (y i j).1)
  dsimp only at hr
  rw [finiteVolumeBBF_inputRole_eq_of_color S (fun i j => (y i j).1) color
    (fun i j => congrFun (congrFun hcolor i) j)] at hr
  dsimp only [p]
  simp only [Function.comp_def, hr]

private theorem sum_color_coordinates
    {Y E : Type*} [Fintype Y] [AddCommMonoid E] (p : Y → Prop) [Fintype (Subtype p)]
    (F G : Y → E) (hFG : ∀ y, p y → F y = G y)
    (hzero : ∀ y, ¬ p y → G y = 0) :
    (∑ y : Subtype p, F y.val) = ∑ y, G y := by
  classical
  have hsub := Finset.sum_subtype (Finset.univ.filter p) (p := p) (F := inferInstance)
    (fun _ => by simp) F
  rw [← hsub]
  calc
    _ = ∑ y ∈ Finset.univ.filter p, G y :=
      Finset.sum_congr rfl fun y hy => hFG y (Finset.mem_filter.mp hy).2
    _ = _ := Finset.sum_subset (Finset.filter_subset _ _) (fun y _ hy =>
      hzero y (fun hp => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)))

private theorem siteOrder_eq_selectionBlocks
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) {r m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (v : JetLeg × Q[Γ] → GeneratorSpace d) (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) :
    let K := finiteVolumeJetChartDecode Γ κ ρ s u
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    finiteVolumeBBFOrderPolynomial C (finiteVolumeBBFSiteWord (d := d))
      (finiteVolumeBBFSiteWordCoefficient Γ τ K weight) black b w v r =
    ∑ f : Fin (r + 1) → Fin (2 * d), ∑ e : Ret[fun i => (f i).val],
      ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
        ∑ color, ∑ y, finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v
          (fun i => (f i).val) (fun _ => u) S color y := by
  intro K weight black
  have hK k (α : Fin (k + 2) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
      (m : Fin (k + 2) → JetMultiIndex) x :
      K k (fun i => (α i, m i)) x = 0 := hu k _ hα x
  have horder := finiteVolumeBBFOrderPolynomial_eq_siteWordSelections Γ τ weight K hK
    (d := d) C b w v r
  dsimp only at horder
  refine horder.trans (Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun color _ => ?_)
  as_aux_lemma =>
    refine sum_color_coordinates
      (fun y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] =>
        (fun i j => decide ((y i j).1.1.val % 2 = 0)) = color)
      (fun y => finiteVolumeBBFSiteSelectionTerm Γ τ weight K C b w v
        ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm ⟨f, ⟨e, S⟩, y⟩))
      (fun y => finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v
        (fun i => (f i).val) (fun _ => u) S color y) ?_ ?_
    · intro y hy
      exact siteSelectionTerm_eq Γ τ κ ρ s C b w v u f e S color y hy
    · intro y hy
      have hi : ∃ i, ¬ jetKernelOneStepWordColorMask (color i) (fun j => (y i j).1) := by
        by_contra hnone
        have hmask (i : Fin (r + 1)) :
            jetKernelOneStepWordColorMask (color i) (fun j => (y i j).1) := by
          by_contra hbad
          exact hnone ⟨i, hbad⟩
        exact hy (funext fun i => (jetKernelOneStepWordColorMask_iff _ _).mp (hmask i))
      obtain ⟨i, hi⟩ := hi
      dsimp only [finiteVolumeBBFSelectionPolynomial]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [finiteVolumeBBFPhysicalInput, hi]),
        mul_zero, zero_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The actual site-word order sum uses the very same degree, retained
selection and color polynomials, with the empty retained sector summed
as its scalar term. -/
theorem finiteVolumeBBFOrderPolynomial_eq_selectionSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹) {m d r : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) :
    let K := finiteVolumeJetChartDecode Γ κ ρ s u
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let v := fun l : JetLeg × Q[Γ] => t • finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2
    ∃ vacuum : ℂ,
      finiteVolumeBBFOrderPolynomial C (finiteVolumeBBFSiteWord (d := d))
        (finiteVolumeBBFSiteWordCoefficient Γ τ K weight) black b w v r =
      (∑ f : Fin (r + 1) → Fin (2 * d),
        ∑ i : Σ (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
          (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val),
          JetKernelOneStepColorFiber (fun i => (f i).val) e.val S,
        (jetKernelOneStepDatumOfFiber (by omega) (fun i => (f i).val)
          i.1.val i.2.1 i.2.2).quotientPhysicalPolynomial
          Γ τ κ ρ s ζ (fun l z => C (b l) (w z)) (fun _ => u) ψ) + vacuum • (1 : Algebra d) := by
  intro K weight black v
  rw [siteOrder_eq_selectionBlocks Γ τ κ ρ s C b w v u hu]
  have hvac (f : Fin (r + 1) → Fin (2 * d)) := finiteVolumeBBF_sum_selectionPolynomial
    Γ τ κ ρ s ζ t ht C b w (fun i => (f i).val) (fun _ => u) (fun _ => hu) ψ
  dsimp only at hvac
  let out (f : Fin (r + 1) → Fin (2 * d)) :=
    ∑ i : Σ (e : Ret[fun i => (f i).val])
      (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val),
        JetKernelOneStepColorFiber (fun i => (f i).val) e.val S,
      (jetKernelOneStepDatumOfFiber (by omega) (fun i => (f i).val)
        i.1.val i.2.1 i.2.2).quotientPhysicalPolynomial
          Γ τ κ ρ s ζ (fun l z => C (b l) (w z)) (fun _ => u) ψ
  have hh : ∃ vac : (Fin (r + 1) → Fin (2 * d)) → ℂ,
      ∀ f, (∑ e : Ret[fun i => (f i).val],
        ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
          ∑ color, ∑ y, finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v
            (fun i => (f i).val) (fun _ => u) S color y) = out f + vac f • 1 := by
    have ht (f : Fin (r + 1) → Fin (2 * d)) : ∃ vac : ℂ,
        (∑ e : Ret[fun i => (f i).val],
          ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
            ∑ color, ∑ y, finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w v
              (fun i => (f i).val) (fun _ => u) S color y) = out f + vac • 1 :=
      ⟨_, hvac f⟩
    exact Classical.axiomOfChoice ht
  obtain ⟨vac, hVac⟩ := hh
  refine ⟨∑ f, vac f, ?_⟩
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ => hVac f

set_option backward.isDefEq.respectTransparency false in
/-- The complete finite chart, assembled with the same weights as the
counted selection bound, reads out to the site-order BBF polynomial
after adding its vacuum scalar. -/
theorem finiteVolumeBBFAssembledChart_eq_orderPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹) {m d r : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (hg : ∀ t l m, C (b (l.1, l.2 + t)) (w (m.1, m.2 + t)) = C (b l) (w m))
    (hcharge : ∀ l m, C (b l) (w m) ≠ 0 →
      jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let K := finiteVolumeJetChartDecode Γ κ ρ s u
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let v := fun l : JetLeg × Q[Γ] => t • finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2
    let unit := fun (l m : JetLeg × Q[Γ]) => ((cΓ * s : ℝ) : ℂ)⁻¹ *
      (((s : ℂ) ^ l.1.2.order)⁻¹ * ((s : ℂ) ^ m.1.2.order)⁻¹ * C (b l) (w m))
    let out := finiteVolumeBBFCanonicalChart Γ (fun f : Fin (r + 1) → Fin (2 * d) =>
      finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ unit (fun i => (f i).val) (fun _ => u))
    let read := fun U => finiteVolumeJetRowPolynomial Γ p
      (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun l => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor l.1, l.2))
      (fun l => ψ l.1 l.2) weight (finiteVolumeJetChartDecode Γ κ ρ (s / 2) U)
    ∃ vacuum : ℂ, read out + vacuum • (1 : Algebra d) =
      finiteVolumeBBFOrderPolynomial C (finiteVolumeBBFSiteWord (d := d))
        (finiteVolumeBBFSiteWordCoefficient Γ τ K weight) black b w v r := by
  intro τ K weight black v unit out read
  obtain ⟨vacuum, hvacuum⟩ :=
    finiteVolumeBBFOrderPolynomial_eq_selectionSum Γ τ κ ρ s ζ t ht C b w u hu ψ (r := r)
  refine ⟨vacuum, ?_⟩
  rw [hvacuum]
  congr 1
  exact (finiteVolumeBBFCanonicalChart_polynomial Γ κ ρ (s / 2)
    (M := Fin 4 × AddChar Q[Γ] ℂ) p Prod.fst
    (fun l => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor l.1, l.2))
    (fun l => ψ l.1 l.2) weight _).trans
      (Finset.sum_congr rfl fun f _ =>
        finiteVolumeBBFColorChartSum_polynomial Γ p θ hθ κ ρ s cΓ hρ hs hcΓ ζ
          (fun l m => C (b l) (w m)) hg hcharge (fun i => (f i).val) (fun _ => u) (fun _ => hu) ψ)

private theorem orderPolynomial_congr_covariance
    {X I : Type*} [Fintype I] {m n d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    (word : I → List X) (coef : I → ℂ) (black : X → Bool)
    (b w : X → Fin m) (b' w' : X → Fin n)
    (v : X → GeneratorSpace d) (r : ℕ)
    (hcov : ∀ l z, black l = true → black z = false → C (b l) (w z) = D (b' l) (w' z)) :
    finiteVolumeBBFOrderPolynomial C word coef black b w v r =
      finiteVolumeBBFOrderPolynomial D word coef black b' w' v r := by
  unfold finiteVolumeBBFOrderPolynomial
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  apply congrArg (fun z : Algebra d => ((r + 1).factorial : ℂ)⁻¹ •
    (∏ i, coef (p i)) • z)
  unfold finiteVolumeBBFWordPolynomial
  apply Finset.sum_congr rfl
  intro S _
  as_aux_lemma =>
    let label := firstTreeInputSlotLabel (word ∘ p)
    let role := firstTreeChoiceRole (black ∘ label) S
    change (if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then _
      else 0) = (if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then _
      else 0)
    split_ifs with h
    · let f := firstTreeRoleCount role .external
      let q := firstTreeRoleCount role .fastBlack
      let σ := firstTreeBalancedRoleEnum role h
      let left (i : Fin q) := σ (Fin.castAdd f (Fin.castAdd q i))
      let right (i : Fin q) := σ (Fin.castAdd f (Fin.natAdd q i))
      have hb i : black (label (left i)) = true := by
        have hh := firstTreeBalancedRoleEnum_black role h i
        change role (left i) = .fastBlack at hh
        unfold role firstTreeChoiceRole at hh
        split_ifs at hh
        simp_all [Function.comp_apply]
      have hw i : black (label (right i)) = false := by
        have hh := firstTreeBalancedRoleEnum_white role h i
        change role (right i) = .fastWhite at hh
        unfold role firstTreeChoiceRole at hh
        split_ifs at hh
        simp_all [Function.comp_apply]
      have hsub : C.submatrix (fun i => b (label (left i))) (fun j => w (label (right j))) =
          D.submatrix (fun i => b' (label (left i))) (fun j => w' (label (right j))) := by
        ext i j
        exact hcov _ _ (hb i) (hw j)
      dsimp only [finiteVolumeBBFChoicePolynomial]
      change gaussianMarkedTreeCoefficient _ id id _ (C.submatrix _ _) _ • _ =
        gaussianMarkedTreeCoefficient _ id id _ (D.submatrix _ _) _ • _
      simp only [label, left, right, σ, role, f, q, Function.comp_def] at hsub
      simp only [Function.comp_def, hsub]
    · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The assembled finite chart and its vacuum scalar give the
shifted-grid shell logarithm at every fixed order. The covariance
is the same normalized quotient pairing used in the chart bounds. -/
theorem finiteVolumeBBFAssembledChart_eq_gridLog
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0)
    (r : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
    let C := Matrix.diagonal (fun j => g (grid j).1 (finiteVolumeBBFGridMomentum Γ τ (grid j)))
    let ψ := finiteVolumeBBFGridField Γ grid
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let read (scale : ℝ) (U : FiniteVolumeJetChart Γ) := finiteVolumeJetRowPolynomial Γ p
      (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
      (fun a => ψ a.1 a.2) weight (finiteVolumeJetChartDecode Γ κ ρ scale U)
    let out := finiteVolumeBBFCanonicalChart Γ (fun f : Fin (r + 1) → Fin (2 * d) =>
      finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ
        (finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)) (fun i => (f i).val) (fun _ => u))
    ∃ vacuum : ℂ, read (s / 2) out + vacuum • (1 : Algebra d) =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap) (read s u)) (r + 1) := by
  intro τ P C ψ weight read out
  let K := finiteVolumeJetChartDecode Γ κ ρ s u
  have hK k (α : Fin (k + 2) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
      (m : Fin (k + 2) → JetMultiIndex) x :
      K k (fun i => (α i, m i)) x = 0 := hu k _ hα x
  let c := cΓ * s
  have hc : 0 < c := mul_pos hcΓ hs
  let unit := finiteVolumeJetBBFUnitPairing Γ τ g s c
  let G (l z : JetLeg × Q[Γ]) :=
    ((c * s ^ (l.1.2.order + z.1.2.order) : ℝ) : ℂ) * unit l z
  let e := Fintype.equivFin (JetLeg × Q[Γ])
  let D := Matrix.of fun i j => G (e.symm i) (e.symm j)
  have hD (l z) : D (e l) (e z) = G l z := by simp [D]
  have hshift (t : Q[Γ]) (l z : JetLeg × Q[Γ]) :
      G (l.1, l.2 + t) (z.1, z.2 + t) = G l z := by
    simp [G, unit, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hcharge (l z : JetLeg × Q[Γ]) (hlz : G l z ≠ 0) :
      jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge z.1 = 0 := by
    have h := right_ne_zero_of_mul hlz
    dsimp only [unit, finiteVolumeJetBBFUnitPairing] at h
    split_ifs at h with hv
    · simp [jetKernelOneStepColorCharge, hv.1, hv.2.1]
    · contradiction
  have hunit (l z : JetLeg × Q[Γ]) :
      (c : ℂ)⁻¹ * (((s : ℂ) ^ l.1.2.order)⁻¹ * ((s : ℂ) ^ z.1.2.order)⁻¹ * G l z) =
        unit l z := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    simp only [G, Complex.ofReal_mul, Complex.ofReal_pow, pow_add]
    field_simp
  obtain ⟨vacuum, hvacuum⟩ := finiteVolumeBBFAssembledChart_eq_orderPolynomial
    Γ p θ hθ κ ρ s cΓ hρ hs hcΓ ζ t ht D e e
    (fun t l z => by simp only [hD]; exact hshift t l z)
    (fun l z hz => hcharge l z (by simpa only [hD] using hz)) u hu ψ (r := r)
  dsimp only at hvacuum
  have hPairing :
      (fun l z => ((cΓ * s : ℝ) : ℂ)⁻¹ *
        (((s : ℂ) ^ l.1.2.order)⁻¹ * ((s : ℂ) ^ z.1.2.order)⁻¹ * D (e l) (e z))) = unit := by
    funext l z
    rw [hD]
    exact hunit l z
  rw [hPairing] at hvacuum
  refine ⟨vacuum, hvacuum.trans ?_⟩
  let B i j := finiteVolumeBBFGridBlack Γ τ (site i) (grid j)
  let W i j := finiteVolumeBBFGridWhite Γ τ (site i) (grid j)
  let M := firstStepGaussianLinearGeneratorMap B W
  let ξ := fun l => site.symm (finiteVolumeBBFSiteLeg Γ l)
  let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
  let field := fun l => if black l then blackVector (ξ l) else whiteVector (ξ l)
  let v := fun l : JetLeg × Q[Γ] => t • finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2
  let C' := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j)
  have hfield : ((P.comp M) ∘ field) = v := by
    funext l
    simpa only [Function.comp_apply, LinearMap.comp_apply, P, LinearMap.smul_apply,
      LinearMap.id_apply, M, field, black, decide_eq_true_eq, v] using
      congrArg (fun x : GeneratorSpace d => t • x)
        (finiteVolumeBBFSiteField_eq_fourierGenerator Γ τ grid site l)
  have hcov (l z : JetLeg × Q[Γ]) (hl : black l = true) (hz : black z = false) :
      D (e l) (e z) = C' (ξ l) (ξ z) := by
    have hb : l.1.1.val % 2 = 0 := of_decide_eq_true hl
    have hw : z.1.1.val % 2 = 1 := by
      have hn : z.1.1.val % 2 ≠ 0 := of_decide_eq_false hz
      omega
    simp only [hD, C', Matrix.of_apply, ξ, site.apply_symm_apply]
    exact (finiteVolumeBBFGridPairing_eq_scaled_unit Γ τ g s c hs hc l z hb hw).symm
  refine (orderPolynomial_congr_covariance D C' (finiteVolumeBBFSiteWord (d := d))
    (finiteVolumeBBFSiteWordCoefficient Γ τ K weight) black e e ξ ξ v r hcov).trans ?_
  rw [← hfield]
  exact finiteVolumeBBFOrderPolynomial_eq_chartLogCoefficient Γ p θ hθ g grid site P weight K hK r

end TiltedIsing.Impl.RG
