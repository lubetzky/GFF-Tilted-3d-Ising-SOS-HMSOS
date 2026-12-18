-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCommonLift
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumScalarCommonLift
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAbsoluteHistory
import Mathlib.Tactic

/-! # Common scalar lift for one allocated Wick history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The allocated field-free history splits before any sum over Wick
histories, allocations, or quotient words. Only ordinary children are
anchored on the baseline fibre. The marked root is the child's first
allocated source slot (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumUnitAllocation_split_of_childLifts
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ c₁ cΓ cg : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D j < Real.pi) (hg : SourceRGShellBounds D j κ c₁ cΓ g)
    (hcost : cΓ ≤ cg) (hc : 0 < cg)
    {r q n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Q[Γ])
    (hblack : ∀ i : Fin q, (α (Fin.castAdd n (Fin.castAdd q i))).1.val % 2 = 0)
    (hwhite : ∀ i : Fin q, (α (Fin.castAdd n (Fin.natAdd q i))).1.val % 2 = 1)
    (b : Fin (r + 1) → ℤ × ℤ) (hb : ∀ i, (b i : Q[Γ]) = x ((a.words i).get (pivot i)))
    (child : (i : Fin (r + 1)) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hTranslate : ∀ i, i ∉ pins → ∀ z t, child i (fun l => z l + t) = child i z)
    (factor : ℂ) (value : Fin (r + 1) → ℂ) :
    let Y (i : Fin (r + 1)) := {z : Fin (a.words i).length → ℤ × ℤ //
      (∀ l, (z l : Q[Γ]) = x ((a.words i).get l)) ∧ (i ∉ pins → z (pivot i) = b i)}
    (∀ i, Summable fun z : Y i => ‖child i z.val‖) →
    (∀ i, HasSum (fun z : Y i => child i z.val) (value i)) →
    let s := infraredScale D.shell j
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D g).value l v
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s))
      (fun l => (α (Fin.castAdd n l), x (Fin.castAdd n l)))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let C (z : Fin (q + q + n) → ℤ × ℤ) :=
      jetKernelOneStepCovariance G (fun l => (α (Fin.castAdd n l), z (Fin.castAdd n l)))
    let X := {z : Fin (q + q + n) → ℤ × ℤ // ∀ l, (z l : Q[Γ]) = x l}
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let ends (z : X) (δ : Image) :=
      ∏ i, child i (fun l => z.val ((a.words i).get l) - (δ.val i).val)
    let zeroImage : Image := ⟨0, rfl, fun _ _ => rfl⟩
    let row (z : X) (δ : Image) (v : ℂ) :=
      (factor * sourceRGWickHistorySign a h * ends z δ) *
        (contractionCovarianceProduct (C z.val) h.2.val * v)
    let planar (z : X) := row z zeroImage (I (C z.val))
    let principal (z : X) := row z zeroImage (I J - I (C z.val))
    let long (v : X × Image) :=
      if ∃ i ∈ pins, v.2.val i ≠ 0 then row v.1 v.2 (I J) else 0
    Summable (fun z => ‖planar z‖) ∧ Summable (fun z => ‖principal z‖) ∧
      Summable (fun v => ‖long v‖) ∧
      (factor * ∏ i, value i) * renormalizedVertexBBFChannel a J h.1.val h.2.val - (∑' z, planar z) =
        (∑' z, principal z) + ∑' v, long v := by
  subst n
  intro Y hChild hValue s G J I C X Image ends zeroImage row planar principal long
  let U (i : Fin (r + 1)) (y : Fin (a.words i).length → ℤ × ℤ) :=
    if i ∈ pins then 0 else child i y
  have hU (i) (y) (t : ℤ × ℤ) : U i (fun l => y l + t) = U i y := by
    by_cases hi : i ∈ pins
    · simp only [U, ite_eq_left hi]
    · simpa only [U, ite_eq_right hi] using hTranslate i hi y t
  have hChoice (i) (y) : (if i ∈ pins then child i else U i) y = child i y := by
    by_cases hi : i ∈ pins <;> simp only [U, hi, ite_true, ite_false]
  have hBase := hmsosSampledShell_inputLiftProduct_hasSum Γ a (L := Unit)
    (fun i _ => if i ∈ pins then child i else U i) (fun _ => ()) x 1
    (fun i y => i ∉ pins → y (pivot i) = b i) value
    (fun i => (hChild i).congr fun z => congrArg norm (hChoice i z.val).symm)
    (fun i => (hValue i).congr_fun fun z => hChoice i z.val)
  simp only [jetKernelOneStepInputProduct, one_mul] at hBase
  have hEnd (z : X) (δ : Image) :
      (∏ i, if i ∈ pins then child i (fun l => z.val ((a.words i).get l) - (δ.val i).val)
          else U i (fun l => z.val ((a.words i).get l))) = ends z δ := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ pins
    · exact ite_eq_left hi
    · simp only [U, ite_eq_right hi, δ.property.2 i hi, AddSubgroup.coe_zero, sub_zero]
  obtain ⟨hP, hPrin, hLong, hS⟩ :=
    hmsosSampledShell_vacuumUnitChannel_split_principal_and_long Γ τ hτ D j κ c₁ cΓ cg g
      hm hg hcost hc a h pins root hroot pivot α x hblack hwhite b hb U child hU factor value
      hBase.1 hBase.2
  have hAtZero (z : X) :
      (∏ i, if i ∈ pins then child i (fun l => z.val ((a.words i).get l) -
          ((0 : Fin (r + 1) → Γ) i).val) else U i (fun l => z.val ((a.words i).get l))) =
        ends z zeroImage := hEnd z zeroImage
  dsimp only at hP hPrin hLong hS
  simp only [hAtZero] at hP hPrin hS
  simp only [hEnd] at hLong hS
  have hImage (δ : Image) : (∃ i ∈ pins, δ.val i ≠ 0) ↔ δ ≠ zeroImage := by
    constructor
    · rintro ⟨i, _, hi⟩ he
      exact hi (congrArg (fun d : Image => d.val i) he)
    · intro hne
      by_contra hn
      apply hne
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ pins
      · exact not_ne_iff.mp (fun h => hn ⟨i, hi, h⟩)
      · exact δ.property.2 i hi
  let S : Set (X × Image) := {v | v.2 ≠ zeroImage}
  let e : (X × {δ : Image // δ ≠ zeroImage}) ≃ S :=
    ⟨fun v => ⟨(v.1, v.2.val), v.2.property⟩, fun v => (v.val.1, ⟨v.val.2, v.property⟩),
      fun _ => rfl, fun _ => rfl⟩
  let f (v : X × Image) := row v.1 v.2 (I J)
  have hInd (v : X × Image) : long v = S.indicator f v := by
    by_cases hv : v.2 ≠ zeroImage
    · rw [Set.indicator_of_mem (show v ∈ S from hv)]
      exact ite_eq_left ((hImage v.2).2 hv)
    · rw [Set.indicator_of_notMem (show v ∉ S from hv)]
      exact ite_eq_right (mt (hImage v.2).mp hv)
  have hNorm : Summable (fun v : S => ‖f v.val‖) :=
    e.summable_iff.mp hLong
  have hLongEq : (∑' v, long v) = ∑' v : X × {δ : Image // δ ≠ zeroImage}, f (e v).val := by
    calc
      _ = ∑' v : S, f v.val := (tsum_congr hInd).trans (tsum_subtype S f).symm
      _ = _ := (e.tsum_eq (fun v : S => f v.val)).symm
  refine ⟨hP, hPrin, ?_, ?_⟩
  · have hi (v : X × Image) : ‖long v‖ = S.indicator (fun v => ‖f v‖) v := by
      rw [hInd]
      by_cases hv : v ∈ S
      · simp only [Set.indicator_of_mem hv]
      · simp only [Set.indicator_of_notMem hv, norm_zero]
    exact (summable_subtype_iff_indicator.mp hNorm).congr (fun v => (hi v).symm)
  · rw [hLongEq]
    exact hS

/-- The scalar atoms are exactly the two signed lifts on a fixed
complete quotient word when the allocated complete-child coefficients
are read on their physical lift fibres. -/
theorem hmsosSampledShell_vacuumWindingAllocation_split_of_childLifts
    [LinearOrder FieldOccurrence] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ i x, ‖τ i x‖ = 1)
    (j : ℕ) (κ c₁ cΓ ρ cg : ℝ)
    (hm : jetWickAdaptedRadius D j < Real.pi) (hg : SourceRGShellBounds D j κ c₁ cΓ (g j))
    (hcost : cΓ ≤ cg) (hc : 0 < cg)
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (e : Fin (m + 1) → CoefficientRgEdge) (owner : Fin (m + 1) → Fin (r + 1)) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    ∀ (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Q[Γ]),
    (∀ i : Fin q, (α (Fin.castAdd n (Fin.castAdd q i))).1.val % 2 = 0) →
    (∀ i : Fin q, (α (Fin.castAdd n (Fin.natAdd q i))).1.val % 2 = 1) →
    ∀ (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
      (base : Fin (r + 1) → ℤ × ℤ),
    (∀ i, (base i : Q[Γ]) = x ((d.family.words i).get (pivot i))) →
    ∀ value : Fin (r + 1) → ℂ,
    let pins := Finset.univ.image owner
    let root := owner 0
    let s := infraredScale D.shell j
    let child (i : Fin (r + 1)) (y : Fin (d.family.words i).length → ℤ × ℤ) :=
      let label := (Fintype.equivFin {k : Fin (m + 1) // owner k = i}).symm
      hmsosSampledShell_planarVacuumChild τ ρ s
        (fun a z => sourceRGMixedRunningChild D g H V w j (d.mask i) a z
          (fun k => e (label k).val))
        (fun k => α ((d.family.words i).get k)) y
    let Y (i : Fin (r + 1)) := {z : Fin (d.family.words i).length → ℤ × ℤ //
      (∀ l, (z l : Q[Γ]) = x ((d.family.words i).get l)) ∧
        (i ∉ pins → z (pivot i) = base i)}
    (∀ i, i ∉ pins → ∀ z b, child i (fun l => z l + b) = child i z) →
    (∀ i, Summable fun z : Y i => ‖child i z.val‖) →
    (∀ i, HasSum (fun z : Y i => child i z.val) (value i)) →
    let X := {z : Fin (q + q + n) → ℤ × ℤ // ∀ l, (z l : Q[Γ]) = x l}
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let zeroImage : Image := ⟨0, rfl, fun _ _ => rfl⟩
    let factor := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let U := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
    let J := jetKernelOneStepCovariance U (fun l => (α (Fin.castAdd n l), x (Fin.castAdd n l)))
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D (g j)).value l v
    let C (z : X) := jetKernelOneStepCovariance G
      (fun l => (α (Fin.castAdd n l), z.val (Fin.castAdd n l)))
    let planar (z : X) := (factor * ∏ i, child i (fun l => z.val ((d.family.words i).get l))) *
      renormalizedVertexBBFChannel d.family (C z) h.1.val h.2.val
    let atom (part : HmsosSampledShellWindingPart) (z : X) (δ : Image) :=
      hmsosSampledShell_vacuumWindingTaylorHistory Γ D g H V w τ j ρ cg d h e owner part
        (fun l => (α l, z.val l)) δ
    Summable (fun z => ‖planar z‖) ∧
    Summable (fun z => ‖atom .principal z zeroImage‖) ∧
    Summable (fun p : X × Image => ‖atom .long p.1 p.2‖) ∧
      (factor * ∏ i, value i) * renormalizedVertexBBFChannel d.family J h.1.val h.2.val -
          (∑' z, planar z) =
        (∑' z, atom .principal z zeroImage) + ∑' p : X × Image, atom .long p.1 p.2 := by
  intro role q n α x hBlack hWhite pivot base hb value pins root s child Y
    hTranslate hChild hVal X Image zeroImage factor U J G C planar atom
  have hRoot : root ∈ pins := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  let I (M : Matrix (Fin q) (Fin q) ℂ) :=
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val d.family.blackVertex d.family.whiteVertex M t h.2.val).det
  let row (z : X) (δ : Image) (v : ℂ) :=
    let ends := ∏ i, child i (fun l => z.val ((d.family.words i).get l) - (δ.val i).val)
    (factor * sourceRGWickHistorySign d.family h * ends) *
      (contractionCovarianceProduct (C z) h.2.val * v)
  have hSlot (z : X) :
      jetKernelOneStepCovariance U (fun l => (α (Fin.castAdd n l), (z.val (Fin.castAdd n l) : Q[Γ]))) = J :=
    congrArg (jetKernelOneStepCovariance U) (funext fun i => Prod.ext rfl (z.property _))
  have hEnds (i : Fin (r + 1)) (z : X) :
      (fun l => z.val ((d.family.words i).get l) - (zeroImage.val i).val) =
        fun l => z.val ((d.family.words i).get l) := by
    funext l
    exact sub_zero _
  have hP (z : X) : row z zeroImage (I (C z)) = planar z := by
    simp only [row, hEnds, planar, renormalizedVertexBBFChannel, sourceRGWickHistorySign, I]
    ac_rfl
  have hPrin (z : X) : row z zeroImage (I J - I (C z)) = atom .principal z zeroImage := by
    simp only [row, hEnds, atom, hmsosSampledShell_vacuumWindingTaylorHistory]
    have hSlot' := hSlot z
    dsimp only [U] at hSlot'
    rw [hSlot']
  have hLong (p : X × Image) :
      (if ∃ i ∈ pins, p.2.val i ≠ 0 then row p.1 p.2 (I J) else 0) = atom .long p.1 p.2 := by
    unfold atom hmsosSampledShell_vacuumWindingTaylorHistory
    dsimp only
    have hSlot' := hSlot p.1
    dsimp only [U] at hSlot'
    rw [hSlot']
  obtain ⟨hAbsP, hAbsPrin, hAbsLong, he⟩ :=
    hmsosSampledShell_vacuumUnitAllocation_split_of_childLifts Γ τ hτ D j κ c₁ cΓ cg (g j)
      hm hg hcost hc d.vacuum d.family h pins root hRoot pivot α x hBlack hWhite base hb
      child hTranslate factor value hChild hVal
  refine ⟨hAbsP.congr (fun z => congrArg norm (hP z)),
    hAbsPrin.congr (fun z => congrArg norm (hPrin z)),
    hAbsLong.congr (fun z => congrArg norm (hLong z)), ?_⟩
  rw [← tsum_congr hP, ← tsum_congr hPrin, ← tsum_congr hLong]
  exact he

end TiltedIsing.Impl.Transfer

end
