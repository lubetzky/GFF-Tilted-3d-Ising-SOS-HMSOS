-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorLocal
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryLocalActivity

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressSeed

/-! # Signed local differences in one common set of incoming units -/

@[expose] public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5InputComponent

open Classical

/-- The dimensionless coordinates of the local change in the old side's units.
The quadratic coefficients convert from the new incoming ratio. The prescribed
quartic is already in normalized units. -/
noncomputable def birthLocalCoordinates {j : ℕ} (H K : Hist j) : JetFlowLocalVector :=
  let c := (H (Fin.last j)).1
  let c' := (K (Fin.last j)).1
  let α := (1 + KernelChart.z H) * (1 + KernelChart.z K)⁻¹
  (fun w => α * c'.1 w - c.1 w,
    (fun w a => α * c'.2.1 w a - c.2.1 w a, c'.2.2 - c.2.2))

/-- The actual local coefficient change in the common old units. Each
sine slope keeps its own occurrence and its original direction. -/
noncomputable def birthLocalKernel (D : KernelChart) {j : ℕ} (H K : Hist j)
    (kind : Item5InputComponent) : JetKernel D.p :=
  let v := birthLocalCoordinates H K
  let ζ := 1 + KernelChart.z H
  let s := infraredScale D.shell j
  match kind with
  | .regular => if D.loc = .taylor then
      (D.embed j ⟨v.1, v.2.1, 0⟩).add (jetLocalQuartic D.p (ζ ^ 2 * v.2.2))
    else JetKernel.zero D.p
  | .mass w => jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * v.1 w)
  | .oldSlope .. | .kinetic .. => JetKernel.zero D.p
  | .quartic => jetLocalQuartic D.p (ζ ^ 2 * v.2.2)

/-- The sine amplitude changes while the ordered slope slot is common
to both sides. -/
noncomputable def birthLocalSlope (D : KernelChart) {j : ℕ} (H K : Hist j)
    (kind : Item5InputComponent) : Option ((Fin 2 × Fin 2) × ℂ) :=
  let β := (1 + KernelChart.z H) * (1 + KernelChart.z K)⁻¹ - 1
  match kind with
  | .oldSlope w a => some ((w, a), (birthLocalCoordinates H K).2.1 w a - β * D.unitJet w a)
  | .kinetic w a => some ((w, a), β * D.unitJet w a)
  | _ => none

private theorem quartic_normalize_value {p : Fin 2 → ℝ × ℝ} {ζ : ℂ}
    (hζ : ζ ≠ 0) (c : ℂ) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    ((jetLocalQuartic p (ζ ^ 2 * c)).normalize ζ).value n l x =
      (jetLocalQuartic p c).value n l x := by
  rw [← oldUnitQuartic_eq]
  simp only [JetKernel.normalize, inv_inv, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ,
    one_pow, one_mul]

private theorem quartic_sub_value {p : Fin 2 → ℝ × ℝ} (c c' : ℂ)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (jetLocalQuartic p (c' - c)).value n l x =
      (jetLocalQuartic p c').value n l x - (jetLocalQuartic p c).value n l x := by
  simp only [jetLocalQuartic, JetKernel.onsite]
  split_ifs <;> ring

private theorem localQuad_normalize_sub (D : KernelChart) (hD : D.loc = .taylor)
    {j : ℕ} (H K : Hist j) (hζ : 1 + KernelChart.z H ≠ 0)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let c := (H (Fin.last j)).1
    let c' := (K (Fin.last j)).1
    let v := birthLocalCoordinates H K
    ((D.embed j ⟨v.1, v.2.1, 0⟩).normalize ζ).value n l x =
      ((D.embed j ⟨c'.1, c'.2.1, 0⟩).normalize ξ).value n l x -
      ((D.embed j ⟨c.1, c.2.1, 0⟩).normalize ζ).value n l x := by
  intro ζ ξ c c' v
  let u : JetFlowLocalVector := (c.1, c.2.1, 0)
  let u' : JetFlowLocalVector := (c'.1, c'.2.1, 0)
  have hv : jetFlowLocalDecode ((ζ * ξ⁻¹) • u' + (-1 : ℂ) • u) = ⟨v.1, v.2.1, 0⟩ := by
    simp [u, u', v, birthLocalCoordinates, jetFlowLocalDecode, sub_eq_add_neg]
    exact ⟨rfl, rfl⟩
  rw [← hv, add_comm ((ζ * ξ⁻¹) • u'), D.embed_affine j]
  have hzero : D.embed j (jetFlowLocalDecode 0) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext d a y
    simp [KernelChart.embed, hD, jetFlowLocalDecode, JetKernel.localize, JetKernel.finSum,
      JetKernel.add, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, JetKernel.zero]
  rw [show (-1 : ℂ) • u = (0 : JetFlowLocalVector) + (-1 : ℂ) • u from (zero_add _).symm,
    D.embed_affine j, hzero]
  let A := D.embed j (jetFlowLocalDecode u')
  let B := D.embed j (jetFlowLocalDecode u)
  change ζ⁻¹ ^ (n / 2) * ((0 + -1 * B.value n l x) + (ζ * ξ⁻¹) * A.value n l x) =
    ξ⁻¹ ^ (n / 2) * A.value n l x - ζ⁻¹ ^ (n / 2) * B.value n l x
  by_cases hn : n = 2
  · subst n
    norm_num only [show (2 : ℕ) / 2 = 1 by decide, pow_one]
    have hz : ζ ≠ 0 := hζ
    calc
      _ = (ζ⁻¹ * ζ) * (ξ⁻¹ * A.value 2 l x) - ζ⁻¹ * B.value 2 l x := by ring
      _ = _ := by rw [inv_mul_cancel₀ hz, one_mul]
  · have hA : A.value n l x = 0 := by
      simp [A, u', KernelChart.embed, hD, jetFlowLocalDecode, JetKernel.localize,
        JetKernel.add, JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, hn]
    rw [hA]
    ring

private theorem regular_sub_value (D : KernelChart) {j : ℕ} (hj : j ≠ 0)
    (H K : Hist j) {Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ}
    (hζ : 1 + KernelChart.z H ≠ 0) (hξ : 1 + KernelChart.z K ≠ 0)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let L := Item5CenteredState.localState D
    ((birthLocalKernel D H K .regular).normalize (1 + KernelChart.z H)).value n l x =
      (L.component K Γ' [] .regular).regular n l x - (L.component H Γ [] .regular).regular n l x := by
  intro L
  cases hD : D.loc
  case sine =>
    simp [birthLocalKernel, hD, Item5CenteredState.component, hj,
      L, Item5CenteredState.localState, JetKernel.zero, JetKernel.normalize]
  case taylor =>
    rw [D.item5TaylorOldLocal_normalize K hj hξ Γ' hD, D.item5TaylorOldLocal_normalize H hj hζ Γ hD]
    simp only [birthLocalKernel, hD, ite_true, KernelChart.item5TaylorOldLocal, JetKernel.normalize_add]
    simp only [JetKernel.add]
    rw [localQuad_normalize_sub D hD H K hζ]
    rw [quartic_normalize_value hζ, quartic_normalize_value hξ, quartic_normalize_value hζ]
    rw [show (birthLocalCoordinates H K).2.2 = (K (Fin.last j)).1.2.2 - (H (Fin.last j)).1.2.2 from rfl,
      quartic_sub_value]
    ring

private theorem mass_normalize_sub (D : KernelChart) {j : ℕ} (H K : Hist j)
    (hζ : 1 + KernelChart.z H ≠ 0) (w : Fin 2)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let s := infraredScale D.shell j
    let c := (H (Fin.last j)).1
    let c' := (K (Fin.last j)).1
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    ((birthLocalKernel D H K (.mass w)).normalize ζ).value n l x =
      ((jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c'.1 w)).normalize ξ).value n l x -
      ((jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.1 w)).normalize ζ).value n l x := by
  intro s c c' ζ ξ
  by_cases hn : n = 2
  · subst n
    simp only [birthLocalKernel, birthLocalCoordinates, JetKernel.normalize, jetLocalQuadratic,
      JetKernel.onsite, show (2 : ℕ) / 2 = 1 by decide, pow_one]
    split_ifs <;> dsimp only [ζ, ξ, c, c', s] <;> (try field_simp [hζ]) <;> ring
  · simp [birthLocalKernel, JetKernel.normalize, jetLocalQuadratic, JetKernel.onsite, hn]

/-- The centered local difference is evaluated on the original Wick slots.
In the sine cases the common orientation is used before taking the
difference of the amplitudes. -/
theorem birthLocal_centered_sub (D : KernelChart) {j r q n : ℕ} (hj : j ≠ 0)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (hζ : 1 + KernelChart.z H ≠ 0) (hξ : 1 + KernelChart.z K ≠ 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (kind : Item5InputComponent) (z : Fin (q + q + n) → JetLeg × Pt) :
    let L := Item5CenteredState.localState D
    let ζ := 1 + KernelChart.z H
    let v := (a.words i).length
    let slope := (birthLocalSlope D H K kind).map fun p => (p.1, ζ⁻¹ * p.2)
    let U : Item5InputComponent.Value := ⟨((birthLocalKernel D H K kind).normalize ζ).value, slope⟩
    (item5CenteredChild a mask (L.component K Γ' [] kind) i z).2 -
      (item5CenteredChild a mask (L.component H Γ [] kind) i z).2 =
      (item5CenteredChild a mask U i z).2 := by
  intro L ζ v slope U
  cases kind with
  | regular =>
    have hL (J : Hist j) (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
        (L.component J γ [] .regular).slope = none := rfl
    simp only [U, slope, birthLocalSlope, Option.map, item5CenteredChild, hL]
    split_ifs with hm
    · exact (regular_sub_value D hj H K (Γ := Γ) (Γ' := Γ') hζ hξ _ _ _).symm
    · exact sub_self _
  | mass w =>
    simp only [L, U, slope, birthLocalSlope, Option.map, Item5CenteredState.component, item5CenteredChild]
    split_ifs with hm
    · exact (mass_normalize_sub D H K hζ w _ _ _).symm
    · simp only [sub_self]
  | quartic =>
    simp only [L, U, slope, birthLocalSlope, Option.map, Item5CenteredState.component, item5CenteredChild]
    split_ifs with hm
    · rw [show birthLocalKernel D H K .quartic =
          jetLocalQuartic D.p (ζ ^ 2 * (birthLocalCoordinates H K).2.2) from rfl,
        quartic_normalize_value hζ, birthLocalCoordinates, quartic_sub_value]
    · simp only [sub_self]
  | oldSlope w axis =>
    simp only [L, U, slope, birthLocalSlope, Option.map, Item5CenteredState.component, item5CenteredChild]
    cases item5OrientedSlope a i (Prod.fst ∘ z) w axis <;> simp only [sub_self]
    split_ifs
    · simp only [birthLocalCoordinates, ζ]
      field_simp [hζ, hξ]
      <;> unfold KernelChart.z at *
      <;> ring
    · simp only [sub_self]
  | kinetic w axis =>
    simp only [L, U, slope, birthLocalSlope, Option.map, Item5CenteredState.component, item5CenteredChild]
    cases item5OrientedSlope a i (Prod.fst ∘ z) w axis <;> simp only [sub_self]
    split_ifs
    · simp only [ζ]
      field_simp [hζ, hξ]
      <;> unfold KernelChart.z at *
      <;> ring
    · simp only [sub_self]

end Item5InputComponent
end TiltedIsing.Impl.RG.Packet3
