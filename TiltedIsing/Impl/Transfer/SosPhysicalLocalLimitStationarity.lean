-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitLaw
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitStationarity

/-! # Stationarity and rooted marginal of the SOS triple

Theorem 6.2 [`thm:sos-gff-complete`]; §6.4 [`sec:sos-physical-limit`]. The triple is an ordinary
field of three-tuples, so its finite physical windows identify the
whole law. Translations and self-rooting use enlarged finite windows.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private def tripleField : SosPhysicalTriple ≃ᵐ (HexCoord → ℤ × ℤ × ℤ) where
  toFun p z := (p 0 z, p 1 z, p 2 z)
  invFun f j z := if j = 0 then (f z).1 else if j = 1 then (f z).2.1 else (f z).2.2
  left_inv p := by funext j z; fin_cases j <;> rfl
  right_inv f := by funext z; exact Prod.ext rfl (Prod.eta _)
  measurable_toFun := by
    change Measurable (fun p : SosPhysicalTriple => fun z : HexCoord => (p 0 z, p 1 z, p 2 z))
    fun_prop
  measurable_invFun := by
    change Measurable (fun f : HexCoord → ℤ × ℤ × ℤ => fun j : Fin 3 => fun z : HexCoord =>
      if j = 0 then (f z).1 else if j = 1 then (f z).2.1 else (f z).2.2)
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro z
    fin_cases j <;> simp <;> fun_prop

/-- The SOS finite physical windows determine the entire triple law. -/
theorem sosPhysicalTripleLaw_eq_of_windows (μ ν : ProbabilityMeasure SosPhysicalTriple)
    (h : ∀ F : Finset HexCoord, μ.map (sosPhysicalTripleWindow F) =
      ν.map (sosPhysicalTripleWindow F)) : μ = ν := by
  apply Subtype.ext
  let P := fun F : Finset HexCoord => (μ.map (sosPhysicalTripleWindow F) :
    Measure ({z : HexCoord // z ∈ F} → ℤ × ℤ × ℤ))
  have hμ : IsProjectiveLimit ((μ : Measure SosPhysicalTriple).map tripleField) P := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) tripleField.measurable]
    rfl
  have hν : IsProjectiveLimit ((ν : Measure SosPhysicalTriple).map tripleField) P := by
    intro F
    rw [Measure.map_map (Finset.measurable_restrict F) tripleField.measurable]
    exact congrArg Subtype.val (h F).symm
  have he := congrArg (fun m => m.map tripleField.symm) (hμ.unique hν)
  rw [Measure.map_map tripleField.symm.measurable tripleField.measurable,
    Measure.map_map tripleField.symm.measurable tripleField.measurable] at he
  simp only [tripleField.symm_comp_self, Measure.map_id] at he
  convert he using 1 <;> rfl

/-- Any two SOS triple limits valid for every winding sequence agree. -/
theorem sosPhysicalTripleLocalLimit_unique
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (μ ν : ProbabilityMeasure SosPhysicalTriple)
    (hμ : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (hν : SosPhysicalTripleLocalLimit β θ₁ θ₂ ν) : μ = ν := by
  obtain ⟨n,Θ₁,Θ₂,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  apply sosPhysicalTripleLaw_eq_of_windows μ ν
  intro F
  exact tendsto_nhds_unique (hμ hβ n Θ₁ Θ₂ hw F) (hν hβ n Θ₁ Θ₂ hw F)

private def shiftWindow (F : Finset HexCoord) (v : HexCoord)
    (w : {z : HexCoord // z ∈ hmsosPhysicalShiftWindowDomain F v} → ℤ × ℤ × ℤ) :
    {z : HexCoord // z ∈ F} → ℤ × ℤ × ℤ := fun z =>
  let a := w ⟨z.val + v, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z.val,z.property,rfl⟩)⟩
  let b := (w ⟨v, Finset.mem_insert_self _ _⟩).2.2
  (a.1 - b, a.2.1 - b, a.2.2 - b)

private theorem shiftWindow_continuous (F : Finset HexCoord) (v : HexCoord) :
    Continuous (shiftWindow F v) := by
  unfold shiftWindow
  fun_prop

private theorem shiftWindow_map (μ : ProbabilityMeasure SosPhysicalTriple)
    (F : Finset HexCoord) (v : HexCoord) :
    (μ.map (sosPhysicalTripleShift v)).map (sosPhysicalTripleWindow F) =
      (μ.map (sosPhysicalTripleWindow (hmsosPhysicalShiftWindowDomain F v))).map (shiftWindow F v) := by
  apply Subtype.ext
  change ((μ : Measure SosPhysicalTriple).map _).map _ = ((μ : Measure SosPhysicalTriple).map _).map _
  rw [Measure.map_map (sosPhysicalTripleWindow_continuous F).measurable
      (sosPhysicalTripleShift_measurable v),
    Measure.map_map (shiftWindow_continuous F v).measurable (sosPhysicalTripleWindow_continuous _).measurable]
  rfl

/-- The stationary finite Gibbs laws give physical stationarity of any
SOS triple limit along admissible windings. -/
theorem sosPhysicalTripleLocalLimit_stationary
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ → ℕ+)
    (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hlocal : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (v : HexCoord) : MeasurePreserving (sosPhysicalTripleShift v)
      (μ : Measure SosPhysicalTriple) (μ : Measure SosPhysicalTriple) := by
  have hn (k : ℕ) : (sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map (sosPhysicalTripleShift v) =
      sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k) :=
    Subtype.ext (sosPhysicalTripleMeasure_stationary β (n k) (Θ₁ k) (Θ₂ k) v).map_eq
  have hμ : μ.map (sosPhysicalTripleShift v) = μ := by
    apply sosPhysicalTripleLaw_eq_of_windows
    intro F
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (hlocal hβ n Θ₁ Θ₂ hw (hmsosPhysicalShiftWindowDomain F v)) (shiftWindow_continuous F v)
    simp only [← shiftWindow_map, hn] at ht
    exact tendsto_nhds_unique ht (hlocal hβ n Θ₁ Θ₂ hw F)
  exact ⟨sosPhysicalTripleShift_measurable v, congrArg Subtype.val hμ⟩

private def selfRootWindow (F : Finset HexCoord)
    (w : {z : HexCoord // z ∈ insert 0 F} → ℤ × ℤ × ℤ) : {z : HexCoord // z ∈ F} → ℤ :=
  fun z => (w ⟨z.val, Finset.mem_insert_of_mem z.property⟩).1 -
    (w ⟨0, Finset.mem_insert_self _ _⟩).1

/-- The self-rooted physical SOS law as a probability measure. -/
def sosPhysicalRootedLaw (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    ProbabilityMeasure (HexCoord → ℤ) :=
  ⟨physicalSosLaw β n Θ₁ Θ₂, physicalSosLaw_isProbabilityMeasure β hβ n Θ₁ Θ₂⟩

/-- The locally limiting triple gives local convergence of the original
physical SOS heights, with the final height set to zero at the root. -/
theorem sosPhysicalTripleLocalLimit_selfRoot
    (β θ₁ θ₂ : ℝ) (μ : ProbabilityMeasure SosPhysicalTriple)
    (hlocal : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ) :
    ∀ hβ : 0 < β, ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∀ F : Finset HexCoord,
        Tendsto (fun k => (sosPhysicalRootedLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map F.restrict)
          atTop (𝓝 ((μ.map sosPhysicalSelfRoot).map F.restrict)) := by
  intro hβ n Θ₁ Θ₂ hw F
  have hc : Continuous (selfRootWindow F) := by unfold selfRootWindow; fun_prop
  have hm (ν : ProbabilityMeasure SosPhysicalTriple) :
      (ν.map (sosPhysicalTripleWindow (insert 0 F))).map (selfRootWindow F) =
      (ν.map sosPhysicalSelfRoot).map F.restrict := by
    apply Subtype.ext
    change ((ν : Measure SosPhysicalTriple).map _).map _ = ((ν : Measure SosPhysicalTriple).map _).map _
    rw [Measure.map_map hc.measurable (sosPhysicalTripleWindow_continuous _).measurable,
      Measure.map_map (Finset.measurable_restrict F) sosPhysicalSelfRoot_measurable]
    rfl
  have hroot (k : ℕ) :
      (sosPhysicalTripleLaw β hβ (n k) (Θ₁ k) (Θ₂ k)).map sosPhysicalSelfRoot =
        sosPhysicalRootedLaw β hβ (n k) (Θ₁ k) (Θ₂ k) :=
    Subtype.ext (sosPhysicalTripleMeasure_selfRoot β (n k) (Θ₁ k) (Θ₂ k))
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hlocal hβ n Θ₁ Θ₂ hw (insert 0 F)) hc
  simpa only [hm, hroot] using ht

end
end TiltedIsing.Impl.Transfer
end
