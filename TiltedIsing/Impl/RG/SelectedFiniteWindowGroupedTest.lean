-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass
public import TiltedIsing.Impl.RG.SelectedReceivingTestedSum

/-! # Signed tests of grouped periodic receiving words -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The engineering and derivative weights are constant in each canonical
word fibre. The full weighted mass thus controls the total variation of
all its transported summands at that word. -/
theorem finiteWindowGroupedFibre_variation_ne_top_of_mass
    {I : Type*} [Countable I] {m : ℕ} (T κ a s r : ℝ) [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (ha : 0 < a) (hs : 0 < s) (p : I → SectorWord m)
    (hpos : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (row : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (hMass : nativeJetFamilyMass (fun i => (p i).1) T κ a s r d row < ⊤)
    (q : SectorWord m) :
    (∑' i : p ⁻¹' {q}, (cast (congrArg (fun y : SectorWord m => VM y.1 m)
      (show p i.val = q from i.property)) (row i.val)).variation univ) ≠ ⊤ := by
  let dirs := selectedPlaneDirections ∘ q.2.1
  let price := ENNReal.ofReal (a^q.1 * (Real.sqrt s)^q.1 *
    s^(ordinaryJetOrder dirs + m) / s^2)
  have hPrice : price ≠ 0 := by
    unfold price
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hTerm (i : p ⁻¹' {q}) :
      price * (cast (congrArg (fun y : SectorWord m => VM y.1 m)
        (show p i.val = q from i.property)) (row i.val)).variation univ ≤
        nativeJetMass T κ a s r (d i.val) (row i.val) := by
    rcases i with ⟨i, hi⟩
    change p i = q at hi
    subst q
    let : Nonempty (Slots (p i).1 m) := ⟨.inl ⟨0, hpos i⟩⟩
    unfold nativeJetMass
    dsimp [dirs, price]
    rw [hd i]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (r*T) κ hκ _
  have h := ENNReal.tsum_le_tsum hTerm
  rw [ENNReal.tsum_mul_left] at h
  have hSmall : (∑' i : p ⁻¹' {q}, nativeJetMass T κ a s r (d i.val) (row i.val)) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun i => nativeJetMass T κ a s r (d i) (row i))).trans_lt hMass
  exact (ENNReal.lt_top_of_mul_ne_top_right ((h.trans_lt hSmall).ne) hPrice).ne

/-- A bounded test of each pinned canonical word can be summed after
grouping the signed rows. Absolute summability across the original labels
allows the resulting word reads to be summed over all degrees. -/
theorem finiteWindowGroupedTest_hasSum_of_mass
    {I : Type*} [Countable I] {m : ℕ} (T κ a s r : ℝ) [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (ha : 0 < a) (hs : 0 < s) (p : I → SectorWord m)
    (hpos : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (row : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (hMass : nativeJetFamilyMass (fun i => (p i).1) T κ a s r d row < ⊤)
    (v : ∀ q : SectorWord m, VM q.1 m)
    (hSetwise : ∀ q E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {q} => (cast (congrArg (fun y : SectorWord m => VM y.1 m)
        (show p i.val = q from i.property)) (row i.val)) E) (v q E))
    (F : ∀ q : SectorWord m, Pos q.1 m → ℂ)
    (hF : ∀ q, Measurable (F q)) (C : SectorWord m → ℝ)
    (hC : ∀ q x, ‖F q x‖ ≤ C q) :
    let test (q : SectorWord m) (V : VM q.1 m) :=
      ∫ᵛ x, F q x ∂[ContinuousLinearMap.mul ℝ ℂ; V]
    Summable (fun i => ‖test (p i) (row i)‖) →
      HasSum (fun q => test q (v q)) (∑' i, test (p i) (row i)) := by
  intro test hAbs
  let read (i : I) := test (p i) (row i)
  have hFibre (q : SectorWord m) :
      HasSum (fun i : p ⁻¹' {q} => read i.val) (test q (v q)) := by
    have h := receivingWord_hasSum_integral_of_setwise _ (v q)
      (finiteWindowGroupedFibre_variation_ne_top_of_mass T κ a s r hκ ha hs p hpos
        d row hd hMass q) (hSetwise q) (F q) (hF q) (hC q)
    refine h.congr_fun fun i => ?_
    rcases i with ⟨i, hi⟩
    change p i = q at hi
    subst q
    rfl
  have hSigma : HasSum (fun i : Σ q : SectorWord m, {i // p i = q} => read i.2.val)
      (∑' i, test (p i) (row i)) :=
    (Equiv.sigmaFiberEquiv p).hasSum_iff.mpr hAbs.of_norm.hasSum
  exact hSigma.sigma hFibre

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
