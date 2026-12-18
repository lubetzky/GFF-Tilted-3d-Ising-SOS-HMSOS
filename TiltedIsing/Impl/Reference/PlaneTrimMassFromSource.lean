-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimMassAssembly
public import TiltedIsing.Impl.Reference.PlaneTrimMassMoments
public import TiltedIsing.Impl.Reference.PlaneLabelMassPlane
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
public import TiltedIsing.Impl.Reference.PositionPlaneTrimFamily
public import TiltedIsing.Impl.Reference.PositionShellAssembly
import Mathlib.Tactic

/-! # Source-mass consequences for the plane trim -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

private theorem trimDirections_length_le_two {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (hDirs : ∀ i, (dirs i).length ≤ 2)
    (b : trim.Branch) (i : Fin f) : (trim.directions b i).length ≤ 2 := by
  cases trim with
  | keep => exact hDirs i
  | quadratic hF _ _ =>
    subst f
    fin_cases i <;> simp [NativePositionTrim.directions, nativeSquareQuadraticDirs]
  | slope hF _ hOrder =>
    subst f
    simp only [ordinaryJetOrder, Fin.sum_univ_two] at hOrder
    change (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b i).length ≤ 2
    fin_cases i
    · simpa [nativeSquareQuadraticSlopeDirs] using hDirs 0
    · change (dirs 1).length + 1 ≤ 2
      omega
  | quartic =>
    simp only [NativePositionTrim.directions, nativeSquareFirstTrimDirs]
    split <;> simp [hDirs]
  | marked _ hm _ =>
    cases hm

/-- Finite plane family mass implies finite scaled Steiner mass for each positive-degree row. -/
theorem scaledSteinerMass_lt_top_of_planeFamilyMass
    {I : Type*} (deg : I → ℕ) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ ρ s r : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hdeg : ∀ ℓ, 0 < deg ℓ)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U ≠ ⊤)
    (ℓ : I) :
    ∫⁻ x, referencePlanar_steinerWeight κ (fun i => r • x i) ∂(U ℓ).variation < ⊤ := by
  have hterm :
      ENNReal.ofReal (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
        s ^ (ordinaryJetOrder (dirs ℓ) + 0) / s ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U ℓ).variation ≠ ⊤ := by
    exact ENNReal.ne_top_of_tsum_ne_top (by simpa [nativeJetPlaneFamilyMass] using hmass) ℓ
  have hcoef : 0 < ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
      s ^ (ordinaryJetOrder (dirs ℓ) + 0) / s ^ 2 := by positivity
  by_contra hnot
  have htop :
      ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U ℓ).variation = ⊤ :=
    top_unique (le_of_not_gt hnot)
  apply hterm
  rw [htop]
  exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hcoef))

/-- The source plane mass supplies the finite variation and first and second displacement moments
needed by the local Taylor subtraction. -/
theorem planeLabelMomentData_of_planeFamilyMass
    {I : Type*} (deg : I → ℕ) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ ρ s r : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hdeg : ∀ ℓ, 0 < deg ℓ)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U ≠ ⊤) :
    ∀ ℓ, IsFiniteMeasure (U ℓ).variation ∧
      (∀ i j : Fin (deg ℓ) ⊕ Fin 0,
        Integrable (fun x => ‖x i - x j‖) (U ℓ).variation) ∧
      (∀ i j : Fin (deg ℓ) ⊕ Fin 0,
        Integrable (fun x => ‖x i - x j‖ ^ 2) (U ℓ).variation) := by
  have hMassRows : ∀ ℓ,
      ∫⁻ x, referencePlanar_steinerWeight κ (fun i => r • x i) ∂(U ℓ).variation < ⊤ :=
    fun ℓ => scaledSteinerMass_lt_top_of_planeFamilyMass deg dirs U κ ρ s r hκ hρ hs hdeg
      hmass ℓ
  have hdata := planeTrimMoments_of_scaledSteinerMass deg U κ r hκ hr hdeg hMassRows
  intro ℓ
  exact ⟨hdata.1 ℓ, hdata.2.1 ℓ, hdata.2.2 ℓ⟩

variable (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
  (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
  (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 0 (dirs ℓ)) (ζ : ℂ)

/-- Incoming plane family mass discharges the finite-measure and moment premises of the trim sum;
the trimmed size data then gives its absolute label summability. -/
theorem planeLabelTrim_hasSum_of_planeMassAndTrimSize
    (κ ρ s r R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hdeg : ∀ ℓ, 0 < deg ℓ)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U ≠ ⊤)
    (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0) (hζ : ζ ≠ 0)
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (col ℓ) ∨ U ℓ = 0)
    {S : ℂ} (hS : HasSum (fun ℓ => planeLabelTerm D deg col dirs U N ℓ β p) S)
    (hR : 0 ≤ R)
    (hsize : PlaneLabelSizeData D (fun x : TrimLabel deg dirs trim => deg x.1)
      (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) R)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ R) :
    Summable (fun ℓ => planeLabelLoc D deg col dirs U N ℓ β p) ∧
      HasSum (fun x : TrimLabel deg dirs trim =>
        planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
          (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p)
        (ζ⁻¹ ^ (N / 2) * (S - ∑' ℓ, planeLabelLoc D deg col dirs U N ℓ β p)) := by
  have hMoment := planeLabelMomentData_of_planeFamilyMass deg dirs U κ ρ s r
    hκ hρ hs hr hdeg hmass
  let hfinLocal : ∀ ℓ, IsFiniteMeasure (U ℓ).variation := fun ℓ => (hMoment ℓ).1
  letI instFinite : ∀ ℓ, IsFiniteMeasure (U ℓ).variation := hfinLocal
  have hmomLocal : ∀ ℓ, ∀ i j : Fin (deg ℓ) ⊕ Fin 0,
      Integrable (fun x => ‖x i - x j‖ ^ 2) (U ℓ).variation :=
    fun ℓ i j => (hMoment ℓ).2.2 i j
  exact planeLabelTrim_hasSum_of_sizeData D deg col dirs U trim ζ N β p hcons hζ hneut
    hmomLocal hS R hR hsize hp

variable (D : AdaptedInfraredCutoffData) {I : Type*} [Countable I]
  (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
  (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 0 (dirs ℓ)) (ζ : ℂ)

/-- The incoming plane mass and the standard branch-mass estimate jointly discharge the moment
and absolute-summability inputs of the labelled trim identity. The scale-compensation inequalities
are explicit so the theorem can be instantiated at one selected chart uniformly in its label. -/
theorem planeLabelTrim_hasSum_of_pretrimMasses
    (κ ρ r Cscale R : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hdeg : ∀ ℓ, 0 < deg ℓ) (hDirs : ∀ ℓ i, (dirs ℓ i).length ≤ 2)
    (hsourceMass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ (r/2) r dirs U ≠ ⊤)
    (hnormalizedMass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ (r/2) r dirs
      (fun ℓ => (ζ⁻¹ ^ (deg ℓ / 2)) • U ℓ) < ⊤)
    (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0) (hζ : ζ ≠ 0)
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (col ℓ) ∨ U ℓ = 0)
    {S : ℂ} (hS : HasSum (fun ℓ => planeLabelTerm D deg col dirs U N ℓ β p) S)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale)
    (hRs : planeSlotConst D * R ≤ Cscale * (r/2))
    (hρCscale : Cscale ^ 2 ≤ ρ)
    (hp : ∀ i, momentumNorm (D.A (p i)) ≤ R) :
    Summable (fun ℓ => planeLabelLoc D deg col dirs U N ℓ β p) ∧
      HasSum (fun x : TrimLabel deg dirs trim =>
        planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
          (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) N x β p)
        (ζ⁻¹ ^ (N / 2) * (S - ∑' ℓ, planeLabelLoc D deg col dirs U N ℓ β p)) := by
  have hSourceData := planeLabelMomentData_of_planeFamilyMass deg dirs U κ ρ (r/2) r
    hκ.le hρ (half_pos hr) hr hdeg hsourceMass
  have hfinite : ∀ ℓ, IsFiniteMeasure (U ℓ).variation := fun ℓ => (hSourceData ℓ).1
  have hbranchMass := nativePositionTrimFamily_plane_mass_le trim hdeg κ ρ r hκ hρ.le hr ζ U
    hfinite
  have hbranchMassLt :
      nativeJetPlaneFamilyMass (fun x : NativePositionTrimFamilyLabel trim => deg x.1)
        κ ρ (r/2) (r/2) (fun x => (trim x.1).directions x.2)
        (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ U) < ⊤ := by
    refine hbranchMass.trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) hnormalizedMass
  have htrimMass :
      nativeJetPlaneFamilyMass (fun x : TrimLabel deg dirs trim => deg x.1)
        κ ρ (r/2) (r/2) (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) < ⊤ := by
    exact hbranchMassLt
  have hdegTrim : ∀ x : TrimLabel deg dirs trim, 0 < deg x.1 := fun x => hdeg x.1
  have hlenTrim : ∀ x : TrimLabel deg dirs trim, ∀ i,
      ((trimDirs deg dirs trim x) i).length ≤ 2 := by
    intro x i
    exact trimDirections_length_le_two (trim x.1) (hDirs x.1) x.2 i
  have hsize : PlaneLabelSizeData D (fun x : TrimLabel deg dirs trim => deg x.1)
      (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) R :=
    planeLabelSizeData_of_planeMass D (fun x : TrimLabel deg dirs trim => deg x.1)
      (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) hκ.le hρ (half_pos hr)
      hdegTrim hlenTrim htrimMass.ne (R := R) hR hCscale hRs hρCscale
  exact planeLabelTrim_hasSum_of_planeMassAndTrimSize D deg col dirs U trim ζ
    κ ρ (r/2) r R hκ.le hρ (half_pos hr) hr hdeg hsourceMass N β p hcons hζ hneut hS
    hR hsize hp

end TiltedIsing.Impl.Reference.Packet7R1

