-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass
import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries

/-! # Common row prices descend to signed prepared word fibres -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A price on each graded row bounds each signed grouped word by the
sum of those prices on its fibre. The fibre envelope has the same total
as the original price, so the bound can be used for many periods with the
same labels and row price. -/
theorem finiteWindowPreparedFibre_mass_le_of_rowEnvelope
    {I : Type*} {m : ℕ} (T κ a s r : ℝ) [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (ha : 0 < a) (hs : 0 < s) (p : I → SectorWord m)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (row : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (v : ∀ q : SectorWord m, VM q.1 m)
    (e : I → ℝ≥0∞) (he : (∑' i, e i) < ⊤)
    (hRow : ∀ i, nativeJetMass T κ a s r (d i) (row i) ≤ e i)
    (hSigned : ∀ q E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord m => VM y.1 m)
          (show p i.val = q from i.property)) (row i.val)) E) (v q E))
    (q : SectorWord m) (hq : 0 < q.1) :
    nativeJetMass T κ a s r (selectedPlaneDirections ∘ q.2.1) (v q) ≤ ∑' i : p ⁻¹' {q}, e i.val := by
  let F := p ⁻¹' ({q} : Set (SectorWord m))
  let U (i : F) : VM q.1 m := cast (congrArg (fun y : SectorWord m => VM y.1 m)
    (show p i.val = q from i.property)) (row i.val)
  let dirs := selectedPlaneDirections ∘ q.2.1
  let W (x : Pos q.1 m) := referenceUV_torusSteinerWeight (r*T) κ (r • x)
  let A := ENNReal.ofReal (a^q.1 * (Real.sqrt s)^q.1 * s^(ordinaryJetOrder dirs + m) / s^2)
  have hA : A ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hTerm (i : F) : A * (∫⁻ x, W x ∂(U i).variation) ≤ e i.val := by
    rcases i with ⟨i,hi⟩
    change p i = q at hi
    subst q
    change nativeJetMass T κ a s r (selectedPlaneDirections ∘ (p i).2.1) (row i) ≤ e i
    simpa only [nativeJetMass, hd i] using hRow i
  have hSum : A * (∑' i : F, ∫⁻ x, W x ∂(U i).variation) ≤ ∑' i : F, e i.val := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hTerm
  have hFinite : (∑' i : F, ∫⁻ x, W x ∂(U i).variation) ≠ ⊤ := by
    have hm := (hSum.trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective e)).trans_lt he
    exact (ENNReal.lt_top_of_mul_ne_top_right hm.ne hA).ne
  let : Nonempty (Slots q.1 m) := ⟨.inl ⟨0,hq⟩⟩
  have hW (x : Pos q.1 m) : 1 ≤ W x := referenceUV_torusSteinerWeight_one_le (r*T) κ hκ _
  have hTotal : (∑' i : F, (U i).variation univ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hFinite
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← lintegral_one]
    exact lintegral_mono hW
  have hVar := receivingWord_variation_le_of_setwise U (v q) hTotal (hSigned q)
  change A * (∫⁻ x, W x ∂(v q).variation) ≤ _
  calc
    _ ≤ A * ∫⁻ x, W x ∂(Measure.sum fun i : F => (U i).variation) :=
      mul_le_mul' le_rfl (lintegral_mono' hVar le_rfl)
    _ ≤ _ := by rw [lintegral_sum_measure]; exact hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
