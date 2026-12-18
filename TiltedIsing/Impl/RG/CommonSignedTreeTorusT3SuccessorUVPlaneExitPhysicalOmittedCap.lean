-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOmittedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVOriginalPlaneDatumReserveBridge
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalConstantLegs
import Mathlib.Tactic

/-! # The plane-exit cap from the address reserve

The exact plane exit is the sum of its omitted rows. Rows of a long omitted history
carry the reserve factor `exp (-c sqrt (s R))`; the original address reserve
(`uvPlanePinnedReservedMass` of `uvOriginalPlaneQuartetRowsOfAddress`) pays their mass.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

private theorem sum_subtype_eq_sum_ite' {T β : Type*} [Fintype T] [AddCommMonoid β]
    (P : T → Prop) [DecidablePred P] (F : T → β) :
    ∑ a : {a // P a}, F a.val = ∑ a, if P a then F a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm

/-- A finitely many pinned positions cover the support: sum of a family `φ` indexed by the
finite `T` is controlled by the pinned reserve, provided `φ` is dominated by `K * G` along an
injection `vOf` of `T` into the outgoing quartets with prescribed pinned coordinate. -/
theorem sum_le_card_mul_of_pinned_cover
    {T : Type*} [Fintype T] {Q : Type*} (pin : Fin 4) (pos : T → Pt)
    (vOf : T → Fin 4 → Q × Pt) (hinj : Function.Injective vOf)
    (hpos : ∀ t, (vOf t pin).2 = pos t) (Pin : Finset Pt)
    (G : (Fin 4 → Q × Pt) → ℝ≥0∞) (φ : T → ℝ≥0∞) (K B : ℝ≥0∞)
    (hφ : ∀ t, φ t ≠ 0 → pos t ∈ Pin)
    (hφG : ∀ t, φ t ≤ K * G (vOf t))
    (hres : ∀ x₀ ∈ Pin, ∑' v : {v : Fin 4 → Q × Pt // (v pin).2 = x₀}, G v.val ≤ B) :
    ∑ t, φ t ≤ K * (Pin.card * B) := by
  classical
  have hsplit (t : T) : φ t = ∑ x₀ ∈ Pin, if pos t = x₀ then φ t else 0 := by
    by_cases h0 : φ t = 0
    · simp [h0]
    · rw [Finset.sum_ite_eq]
      simp [hφ t h0]
  have hfib (x₀ : Pt) (hx : x₀ ∈ Pin) :
      (∑ t, if pos t = x₀ then φ t else 0) ≤ K * B := by
    calc
      (∑ t, if pos t = x₀ then φ t else 0) ≤ ∑ t, if pos t = x₀ then K * G (vOf t) else 0 :=
        Finset.sum_le_sum fun t _ => by split_ifs <;> simp [hφG t]
      _ = K * ∑ t, if pos t = x₀ then G (vOf t) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp
      _ ≤ K * B := by
        refine mul_le_mul' le_rfl ?_
        have hs : (∑ t, if pos t = x₀ then G (vOf t) else 0) =
            ∑ t : {t : T // pos t = x₀}, G (vOf t.val) :=
          (sum_subtype_eq_sum_ite' (fun t : T => pos t = x₀) (fun t => G (vOf t))).symm
        rw [hs, ← tsum_fintype (L := SummationFilter.unconditional _)]
        let f : {t : T // pos t = x₀} → {v : Fin 4 → Q × Pt // (v pin).2 = x₀} :=
          fun t => ⟨vOf t.val, (hpos t.val).trans t.property⟩
        have hf : Function.Injective f := fun a b hab =>
          Subtype.ext (hinj (congrArg Subtype.val hab))
        exact (ENNReal.tsum_comp_le_tsum_of_injective hf (fun v => G v.val)).trans (hres x₀ hx)
  calc
    ∑ t, φ t = ∑ t, ∑ x₀ ∈ Pin, if pos t = x₀ then φ t else 0 :=
      Finset.sum_congr rfl fun t _ => hsplit t
    _ = ∑ x₀ ∈ Pin, ∑ t, if pos t = x₀ then φ t else 0 := Finset.sum_comm
    _ ≤ ∑ x₀ ∈ Pin, K * B := Finset.sum_le_sum fun x₀ hx => hfib x₀ hx
    _ = K * (Pin.card * B) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The exterior coefficient of the four ordered section generators, as it appears in the
tagged section polynomial. -/
@[expose] noncomputable def uvPlaneSectionWedge {m d : ℕ} {V : Finset Pt}
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) (α : Fin 4 → JetLeg) (x : Fin 4 → V) : ℂ :=
  (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
    (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))

/-- The length-weighted mass of the original quartet rows at an ordered outgoing word is
the sum over nested addresses of the length weight times the absolute unsampled amplitude. -/
theorem uvOriginalPlaneQuartetRows_reservedMass_eq
    {H : Type} [Fintype H] {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (raw : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (L : UVPlaneQuartetNestedAddress F H → ℝ) (b : Fin 4 → JetLeg) (x : Fin 4 → Pt)
    (s c : ℝ) :
    ((uvOriginalPlaneQuartetRowsOfAddress F g raw [] 4 b x).reservedMass L s c) =
      ∑ h : UVPlaneQuartetNestedAddress F H,
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) *
          ‖h.weight g raw (fun i => (b i, x i)) (fun _ _ => 1)‖ₑ := by
  unfold PhysicalT3PlaneRows.reservedMass
  rfl

/-- Rows of length at least `R` are paid by the reserve factor `exp (-c sqrt (s R))`. -/
theorem enorm_le_exp_mul_of_long {s c R l : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (hl : R ≤ l)
    (z : ℝ≥0∞) :
    z ≤ ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R))) *
      (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * l))) * z) := by
  have hsq : Real.sqrt (s * R) ≤ Real.sqrt (s * l) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl hs)
  have h1 : 1 ≤ Real.exp (-c * Real.sqrt (s * R)) * Real.exp (c * Real.sqrt (s * l)) := by
    rw [← Real.exp_add]
    apply Real.one_le_exp
    nlinarith [mul_le_mul_of_nonneg_left hsq hc]
  calc
    z = 1 * z := (one_mul z).symm
    _ ≤ ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R)) * Real.exp (c * Real.sqrt (s * l))) * z :=
      mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal h1) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]

/-- Total jet order of an outgoing word of four legs is at most eight. -/
theorem jetWordOrder_le_eight (a : Fin 4 → JetLeg) : jetWordOrder a ≤ 8 := by
  unfold jetWordOrder
  calc
    ∑ i, (a i).2.order ≤ ∑ _i : Fin 4, 2 :=
      Finset.sum_le_sum fun i _ => (a i).2.property
    _ = 8 := by simp

/-- A uniform lower bound for the jet weight of an outgoing word. -/
theorem min_pow_le_pow_jetWordOrder {s : ℝ} (hs : 0 < s) (a : Fin 4 → JetLeg) :
    (min 1 s) ^ 8 ≤ s ^ jetWordOrder a := by
  have hn := jetWordOrder_le_eight a
  by_cases h : s ≤ 1
  · rw [min_eq_right h]
    exact pow_le_pow_of_le_one hs.le h hn
  · push_neg at h
    rw [min_eq_left h.le]
    simpa using one_le_pow₀ h.le (n := jetWordOrder a)

/-- The absolute coefficient mass of the independent plane exit, on its own tagged support,
is at most `W * #Pin * exp (-c sqrt (s R)) * B / (min 1 s)^8`.

This is conditional on the following inputs. (i) The windows are nested (`hS hB hIS hIB`).
(ii) Every nested address of the complete window outside the retained window has length at
least `R` (`hlong`). (iii) The section wedge coefficient is bounded by `W` and vanishes unless
the pinned slot lies in the finite set `Pin` (`hW hsupp`). (iv) The original address reserve
of the complete window, with the length weight `exp (c sqrt (s L))`, is at most `Bres` at each
pin in `Pin` (`hres`, in the form consumed by `uvOriginalPlaneUnary_longSampleMass_le_of_addressReserve`).
It proves no reserve: `hres` is to be supplied by the physical reserve. -/
theorem uvPlaneTaggedSectionMaskComplement_support_coeffMass_le_of_addressReserve
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {n b d m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (hS : kept.self ⊆ full.self) (hB : kept.branch ⊆ full.branch)
    (hIS : ∀ d ∈ kept.self, kept.internal d.datum.pairs ⊆ full.internal d.datum.pairs)
    (hIB : ∀ d ∈ kept.branch, kept.internal d.2.pairs ⊆ full.internal d.2.pairs)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace b)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (orders : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d)))
    (childLength : UVPlaneFastRawAddress A orders b → ℝ)
    {κ s c R W : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hc : 0 ≤ c) (hW0 : 0 ≤ W)
    (hlong : ∀ h : UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b),
      ¬ h.inWindow kept → R ≤ h.length childLength)
    (pin : Fin 4) (Pin : Finset Pt)
    (hsupp : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V),
      uvPlaneSectionWedge ix emit I α x ≠ 0 → (x pin).val ∈ Pin)
    (hW : ∀ (α : Fin 4 → JetLeg) (x : Fin 4 → V), ‖uvPlaneSectionWedge ix emit I α x‖ ≤ W)
    {Bres : ℝ≥0∞} (hBres : Bres ≠ ⊤)
    (hres : ∀ x₀ ∈ Pin, uvPlanePinnedReservedMass
        (uvOriginalPlaneQuartetRowsOfAddress full g
          (fun (h : UVPlaneFastRawAddress A orders b) (w : SourceWord) (k : ℕ)
            (α : Fin k → JetLeg) (x : Fin k → Pt) =>
            if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0))
        (fun _ _ => UVPlaneQuartetNestedAddress.length (F := full) childLength)
        κ s c pin x₀ ≤ Bres) :
    (∑ ν ∈ (uvPlaneTaggedSectionMaskComplement full kept g
        (physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J) V ix emit I).support,
      ‖(uvPlaneTaggedSectionMaskComplement full kept g
        (physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J) V ix emit I).coeff ν‖) ≤
      W * Pin.card * Real.exp (-c * Real.sqrt (s * R)) * Bres.toReal / (min 1 s) ^ 8 := by
  classical
  let fastRow : UVPlaneFastRawAddress A orders b → SourceWord → (k : ℕ) → (Fin k → JetLeg) →
      (Fin k → Pt) → ℂ :=
    fun h w k α x => if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0
  let N := UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b)
  let L : N → ℝ := UVPlaneQuartetNestedAddress.length (F := full) childLength
  let wrow (α : Fin 4 → JetLeg) (x : Fin 4 → V) (h : N) : ℂ :=
    h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1)
  let Wd (α : Fin 4 → JetLeg) (x : Fin 4 → V) : ℂ := uvPlaneSectionWedge ix emit I α x
  let f (α : Fin 4 → JetLeg) (x : Fin 4 → V) (h : N) : ℝ :=
    if h.inWindow kept then 0 else ‖Wd α x * wrow α x h‖
  let X : ℝ := ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V, ∑ h : N, f α x h
  have hmass : (∑ ν ∈ (uvPlaneTaggedSectionMaskComplement full kept g
        (physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J) V ix emit I).support,
      ‖(uvPlaneTaggedSectionMaskComplement full kept g
        (physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J) V ix emit I).coeff ν‖) ≤
      X :=
    uvPlaneTaggedSectionMaskComplement_support_coeffMass_le_omittedRows full kept g hS hB hIS hIB
      C loc lift A amp tag orders sites J V ix emit I
  have hf0 (α : Fin 4 → JetLeg) (x : Fin 4 → V) (h : N) : 0 ≤ f α x h := by
    unfold f
    split_ifs
    exacts [le_rfl, norm_nonneg _]
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun h _ => hf0 α x h
  -- the carrier of the pinned cover
  let T := (Fin 4 → JetLeg) × (Fin 4 → V)
  let vOf (t : T) : Fin 4 → JetLeg × Pt := fun i => (t.1 i, (t.2 i).val)
  have hinj : Function.Injective vOf := by
    intro t t' h
    have h1 : ∀ i, t.1 i = t'.1 i := fun i => congrArg Prod.fst (congrFun h i)
    have h2 : ∀ i, (t.2 i : Pt) = (t'.2 i : Pt) := fun i => congrArg Prod.snd (congrFun h i)
    exact Prod.ext (funext h1) (funext fun i => Subtype.ext (h2 i))
  let rows := uvOriginalPlaneQuartetRowsOfAddress full g fastRow
  let G (v : Fin 4 → JetLeg × Pt) : ℝ≥0∞ :=
    ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v) * jetPositionWeight κ s (Prod.snd ∘ v)) *
      (rows [] 4 (Prod.fst ∘ v) (Prod.snd ∘ v)).reservedMass L s c
  have hres' : ∀ x₀ ∈ Pin, ∑' v : {v : Fin 4 → JetLeg × Pt // (v pin).2 = x₀}, G v.val ≤ Bres :=
    fun x₀ hx => hres x₀ hx
  let E : ℝ := Real.exp (-c * Real.sqrt (s * R))
  let m0 : ℝ := (min 1 s) ^ 8
  have hm0 : 0 < m0 := pow_pos (lt_min one_pos hs) 8
  -- the per-row bound
  let φ (t : T) : ℝ≥0∞ := ∑ h : N, ENNReal.ofReal (f t.1 t.2 h)
  have hωrow (t : T) (h : N) :
      ENNReal.ofReal (f t.1 t.2 h) ≤ ENNReal.ofReal W * (ENNReal.ofReal E *
        (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) * ‖wrow t.1 t.2 h‖ₑ)) := by
    by_cases hw : h.inWindow kept
    · simp [f, hw]
    · have hfe : ENNReal.ofReal (f t.1 t.2 h) = ‖Wd t.1 t.2‖ₑ * ‖wrow t.1 t.2 h‖ₑ := by
        simp only [f, hw, ite_false]
        rw [ofReal_norm, enorm_mul]
      rw [hfe]
      have h1 : ‖Wd t.1 t.2‖ₑ ≤ ENNReal.ofReal W := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hW _ _)
      exact mul_le_mul' h1 (enorm_le_exp_mul_of_long hs.le hc (hlong h hw) _)
  have hrmeq (t : T) : (rows [] 4 (Prod.fst ∘ vOf t) (Prod.snd ∘ vOf t)).reservedMass L s c =
      ∑ h : N, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) * ‖wrow t.1 t.2 h‖ₑ :=
    uvOriginalPlaneQuartetRows_reservedMass_eq full g fastRow L (Prod.fst ∘ vOf t)
      (Prod.snd ∘ vOf t) s c
  have hφG (t : T) : ENNReal.ofReal m0 * φ t ≤
      (ENNReal.ofReal W * ENNReal.ofReal E) * G (vOf t) := by
    let S := ∑ h : N, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) * ‖wrow t.1 t.2 h‖ₑ
    have hφ1 : φ t ≤ ENNReal.ofReal W * (ENNReal.ofReal E * S) := by
      calc
        φ t ≤ ∑ h : N, ENNReal.ofReal W * (ENNReal.ofReal E *
            (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * L h))) * ‖wrow t.1 t.2 h‖ₑ)) :=
          Finset.sum_le_sum fun h _ => hωrow t h
        _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hlow : m0 ≤ s ^ jetWordOrder (Prod.fst ∘ vOf t) *
        jetPositionWeight κ s (Prod.snd ∘ vOf t) :=
      (min_pow_le_pow_jetWordOrder hs _).trans
        (le_mul_of_one_le_right (pow_nonneg hs.le _) (one_le_jetPositionWeight hκ s _))
    have hmin : ENNReal.ofReal m0 * S ≤ G (vOf t) := by
      change _ ≤ ENNReal.ofReal _ * (rows [] 4 (Prod.fst ∘ vOf t) (Prod.snd ∘ vOf t)).reservedMass L s c
      rw [hrmeq t]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hlow) le_rfl
    calc
      ENNReal.ofReal m0 * φ t ≤ ENNReal.ofReal m0 * (ENNReal.ofReal W * (ENNReal.ofReal E * S)) :=
        mul_le_mul' le_rfl hφ1
      _ = (ENNReal.ofReal W * ENNReal.ofReal E) * (ENNReal.ofReal m0 * S) := by ring
      _ ≤ _ := mul_le_mul' le_rfl hmin
  have hφsupp (t : T) : ENNReal.ofReal m0 * φ t ≠ 0 → (t.2 pin).val ∈ Pin := by
    intro hne
    apply hsupp t.1 t.2
    intro hz
    apply hne
    have h0 : φ t = 0 := by
      refine Finset.sum_eq_zero fun h _ => ?_
      have : f t.1 t.2 h = 0 := by
        by_cases hw : h.inWindow kept <;> simp [f, hw, Wd, hz]
      simp [this]
    simp [h0]
  have hM1 := sum_le_card_mul_of_pinned_cover (T := T) (Q := JetLeg) pin
    (fun t => (t.2 pin).val) vOf hinj (fun t => rfl) Pin G
    (fun t => ENNReal.ofReal m0 * φ t) (ENNReal.ofReal W * ENNReal.ofReal E) Bres hφsupp hφG hres'
  -- from ENNReal back to real numbers
  have hA : ENNReal.ofReal X = ∑ t : T, φ t := by
    show ENNReal.ofReal X = ∑ t : (Fin 4 → JetLeg) × (Fin 4 → V), φ t
    rw [Fintype.sum_prod_type]
    simp only [X]
    rw [ENNReal.ofReal_sum_of_nonneg (fun α _ => Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun h _ => hf0 α x h)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => Finset.sum_nonneg fun h _ => hf0 α x h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => hf0 α x h)]
  have hB1 : ENNReal.ofReal (m0 * X) ≤
      ENNReal.ofReal W * ENNReal.ofReal E * ((Pin.card : ℝ≥0∞) * Bres) := by
    rw [ENNReal.ofReal_mul hm0.le, hA, Finset.mul_sum]
    exact hM1
  have hne : ENNReal.ofReal W * ENNReal.ofReal E * ((Pin.card : ℝ≥0∞) * Bres) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hBres)
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne).mp hB1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hW0,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_natCast] at hreal
  have hX : X ≤ W * E * (Pin.card * Bres.toReal) / m0 := by
    rw [le_div_iff₀ hm0]
    linarith
  calc
    _ ≤ X := hmass
    _ ≤ W * E * (Pin.card * Bres.toReal) / m0 := hX
    _ = W * Pin.card * Real.exp (-c * Real.sqrt (s * R)) * Bres.toReal / (min 1 s) ^ 8 := by
      simp only [E, m0]
      ring

end TiltedIsing.Impl.RG.Packet3
