-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerWords
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner

/-! # The actual finite ordinary seed on the prepared carrier -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The finite calibrated seed groups on a common physical cutoff-first
tail with a strictly positive spatial exponent. The signed setwise sum
and the degree and Steiner prices use the same fibres. -/
theorem selectedFiniteWindowCalibratedOrdinaryWords_of_steinerMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (A B : ℝ) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ κ > 0, ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∃ M : AuxiliaryCompensatedWord → ℝ≥0∞,
        (∑' p, M p) < ⊤ ∧ ENNReal.ofReal B * (∑' p, M p) ≤ 2⁻¹ ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨D,L,hL,N⟩
          let z := zAt w g 0
          ∀ (T : ℝ) [Fact (0 < T)], ‖z‖ ≤ 1/2 ∧
            ∃ U : SelectedPlaneWords, ∀ q : SectorWord 0,
              let V := U q.1 0 q.2.1 q.2.2
              ENNReal.ofReal (A^q.1) * (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂V.variation) ≤
                (∑' p : auxiliaryCompensatedSectorWord ⁻¹' {q}, M p.val) ∧
              ∀ E, MeasurableSet E →
                HasSum (fun p : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
                  (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
                    (show auxiliaryCompensatedSectorWord p.val = q from p.property))
                    (auxiliaryCompensatedMeasure w g T z p.val)) E) (V E) := by
  obtain ⟨κ,hκ,d,hd,H⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass P A B hA hB
  refine ⟨κ,hκ,d,hd,?_⟩
  intro i g hg D
  obtain ⟨M,hM,hSmall,hTail⟩ := H i g hg
  refine ⟨M,hM,hSmall,?_⟩
  filter_upwards [hTail] with L hL'
  intro hL
  filter_upwards [hL' hL] with N hN
  intro w z T hT
  obtain ⟨hz,hWord⟩ := hN T
  refine ⟨hz,?_⟩
  let wt (f : ℕ) (x : Pos f 0) :=
    ENNReal.ofReal (A^f) * referenceUV_torusSteinerWeight T κ x
  have hPos (p : AuxiliaryCompensatedWord) : 0 < auxiliaryCompensatedDegree p := by
    cases p <;> simp [auxiliaryCompensatedDegree]
  have hOne (f : ℕ) (hf : 0 < f) (x : Pos f 0) : 1 ≤ wt f x := by
    letI : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
    calc
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ wt f x := mul_le_mul'
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hA))
        (referenceUV_torusSteinerWeight_one_le T κ hκ.le x)
  let wgt (f : ℕ) (x : Pos f 0) := if 0 < f then wt f x else 1
  have hW (f : ℕ) (x : Pos f 0) : 1 ≤ wgt f x := by
    by_cases hf : 0 < f
    · simpa only [wgt,if_pos hf] using hOne f hf x
    · simp [wgt,hf]
  have hRow (p : AuxiliaryCompensatedWord) :
      (∫⁻ x, wgt (auxiliaryCompensatedDegree p) x
        ∂(auxiliaryCompensatedMeasure w g T z p).variation) ≤ M p := by
    simp only [wgt,if_pos (hPos p),wt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact hWord p
  obtain ⟨U,hU⟩ := finiteWindowCalibratedOrdinaryWords_of_seedMass _ wgt hW M hM.ne hRow
  refine ⟨U,fun q => ⟨?_,(hU q).2⟩⟩
  by_cases hq : 0 < q.1
  · simpa only [wgt,if_pos hq,wt,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using (hU q).1
  · haveI : IsEmpty (auxiliaryCompensatedSectorWord ⁻¹' {q}) :=
      ⟨fun p => hq ((congrArg Sigma.fst (show auxiliaryCompensatedSectorWord p.val = q
        from p.property)) ▸ hPos p.val)⟩
    have hZero : U q.1 0 q.2.1 q.2.2 = 0 := by
      ext E hE
      rw [← ((hU q).2 E hE).tsum_eq, tsum_empty, VectorMeasure.zero_apply]
    simp [hZero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
