-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import TiltedIsing.Impl.Transfer.WitnessGoodTwist
import Mathlib.Tactic

public section
namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

noncomputable section

/-- The half-open square used to parameterize one centered reciprocal cell. -/
@[expose] def rgCenteredCellCoordinates : Set (ℝ × ℝ) :=
  Set.Ico (-(1/2)) (1/2) ×ˢ Set.Ico (-(1/2)) (1/2)

/-- Applying `2π B⁻ᵀ` to a coordinate in the centered unit square gives
the displacement from the cell's center, modulo the Fourier periods. -/
@[expose] def rgCenteredCellDisplacement (B : RGPeriodBasis) (e : ℝ × ℝ) : FourierTorus :=
  rgMomentumPoint B ((2 * Real.pi) * e.1, (2 * Real.pi) * e.2) 0

private theorem rgMomentumPoint_shift (B : RGPeriodBasis) (θ e : ℝ × ℝ) (m : ℤ × ℤ) :
    rgMomentumPoint B (θ.1 + (2 * Real.pi) * e.1, θ.2 + (2 * Real.pi) * e.2) m =
      rgMomentumPoint B θ m + rgCenteredCellDisplacement B e := by
  apply Prod.ext <;>
    simp only [rgCenteredCellDisplacement, rgMomentumPoint, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, zero_add] <;>
    rw [← AddCircle.coe_add] <;> congr 1 <;> ring

private theorem rgPeriodPhase_add (u v : ℤ) (k l : FourierTorus) :
    rgPeriodPhase u v (k + l) = rgPeriodPhase u v k + rgPeriodPhase u v l := by
  simp only [rgPeriodPhase, Prod.fst_add, Prod.snd_add, smul_add]
  abel

private theorem centeredCoordinate_eq_of_phase_eq {a b : ℝ}
    (ha : a ∈ Set.Ico (-(1/2) : ℝ) (1/2)) (hb : b ∈ Set.Ico (-(1/2) : ℝ) (1/2))
    (h : ((2 * Real.pi * a : ℝ) : AddCircle (2 * Real.pi)) = (2 * Real.pi * b : ℝ)) :
    a = b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have hP : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [zsmul_eq_mul] at hn
  have heq : (n : ℝ) = a - b := by
    apply mul_right_cancel₀ hP.ne'
    linear_combination hn
  have hnneg : (-1 : ℤ) < n := by
    exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith [ha.1, hb.2])
  have hnpos : n < (1 : ℤ) := by
    exact_mod_cast (show (n : ℝ) < 1 by linarith [ha.2, hb.1])
  rw [show n = 0 by omega, Int.cast_zero] at heq
  linarith

/-- Statement for the centered-cell tiling used in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`].
The centered reciprocal parallelograms, with half-open sides, tile the
Fourier torus (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). Every point has a unique decomposition into
a grid center and a displacement in centered cell coordinates. -/
theorem existsUnique_rgMomentumGrid_centeredCell (B : RGPeriodBasis) (θ : ℝ × ℝ)
    (p : FourierTorus) :
    ∃! z : FourierTorus × (ℝ × ℝ), z.1 ∈ rgMomentumGrid B θ ∧
      z.2 ∈ rgCenteredCellCoordinates ∧ p = z.1 + rgCenteredCellDisplacement B z.2 := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨x⟩ := p₁
  obtain ⟨y⟩ := p₂
  let P := 2 * Real.pi
  have hP : 0 < P := Real.two_pi_pos
  let u := ((B.a : ℝ) * x + B.c * y - θ.1) / P
  let v := ((B.b : ℝ) * x + B.d * y - θ.2) / P
  let m : ℤ × ℤ := (⌊u + 1/2⌋, ⌊v + 1/2⌋)
  let e : ℝ × ℝ := (u - m.1, v - m.2)
  let k := rgMomentumPoint B θ m
  have heI (t : ℝ) : t - (⌊t + 1/2⌋ : ℤ) ∈ Set.Ico (-(1/2) : ℝ) (1/2) := by
    exact ⟨by linarith [Int.floor_le (t+1/2)], by linarith [Int.lt_floor_add_one (t+1/2)]⟩
  have he : e ∈ rgCenteredCellCoordinates := ⟨heI u, heI v⟩
  have h₁ : P * (m.1 : ℝ) + (θ.1 + P * e.1) = (B.a : ℝ) * x + B.c * y := by
    change P * (m.1 : ℝ) + (θ.1 + P * (u - m.1)) = _
    dsimp only [u]
    field_simp [hP.ne']
    ring
  have h₂ : P * (m.2 : ℝ) + (θ.2 + P * e.2) = (B.b : ℝ) * x + B.d * y := by
    change P * (m.2 : ℝ) + (θ.2 + P * (v - m.2)) = _
    dsimp only [v]
    field_simp [hP.ne']
    ring
  have hp : ((x : AddCircle P), (y : AddCircle P)) = k + rgCenteredCellDisplacement B e := by
    rw [← rgMomentumPoint_shift]
    unfold rgMomentumPoint
    change ((x : AddCircle P), (y : AddCircle P)) =
      ((↑(B.i₁₁ * (P * (m.1 : ℝ) + (θ.1 + P * e.1)) +
          B.i₂₁ * (P * (m.2 : ℝ) + (θ.2 + P * e.2))) : AddCircle P),
        (↑(B.i₁₂ * (P * (m.1 : ℝ) + (θ.1 + P * e.1)) +
          B.i₂₂ * (P * (m.2 : ℝ) + (θ.2 + P * e.2))) : AddCircle P))
    rw [h₁, h₂]
    apply Prod.ext
    · apply congrArg (fun t : ℝ => (t : AddCircle P))
      calc
        _ = ((B.a : ℝ) * B.i₁₁ + B.b * B.i₂₁) * x +
            ((B.c : ℝ) * B.i₁₁ + B.d * B.i₂₁) * y := by rw [B.left₁₁, B.left₂₁]; ring
        _ = _ := by ring
    · apply congrArg (fun t : ℝ => (t : AddCircle P))
      calc
        _ = ((B.a : ℝ) * B.i₁₂ + B.b * B.i₂₂) * x +
            ((B.c : ℝ) * B.i₁₂ + B.d * B.i₂₂) * y := by rw [B.left₁₂, B.left₂₂]; ring
        _ = _ := by ring
  refine ⟨(k,e), ⟨rgMomentumPoint_mem_rgMomentumGrid B θ m, he, hp⟩, ?_⟩
  rintro ⟨l,f⟩ ⟨hl,hf,hp'⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
  let l := rgMomentumPoint B θ j
  have hf' : f ∈ rgCenteredCellCoordinates := hf
  have heq : l + rgCenteredCellDisplacement B f = k + rgCenteredCellDisplacement B e :=
    hp'.symm.trans hp
  have hm := rgMomentumPoint_periodPhases B θ m
  have hj := rgMomentumPoint_periodPhases B θ j
  have hd (g : ℝ × ℝ) :
      rgPeriodPhase B.a B.c (rgCenteredCellDisplacement B g) =
        ((2 * Real.pi * g.1 : ℝ) : AddCircle (2 * Real.pi)) ∧
      rgPeriodPhase B.b B.d (rgCenteredCellDisplacement B g) =
        ((2 * Real.pi * g.2 : ℝ) : AddCircle (2 * Real.pi)) :=
    rgMomentumPoint_periodPhases B (2 * Real.pi * g.1, 2 * Real.pi * g.2) 0
  have heq₁ := congrArg (rgPeriodPhase B.a B.c) heq
  have heq₂ := congrArg (rgPeriodPhase B.b B.d) heq
  simp only [rgPeriodPhase_add, l, k, hj.1, hm.1, (hd f).1, (hd e).1] at heq₁
  simp only [rgPeriodPhase_add, l, k, hj.2, hm.2, (hd f).2, (hd e).2] at heq₂
  have hfe : f = e := Prod.ext (centeredCoordinate_eq_of_phase_eq hf'.1 he.1
    (add_left_cancel heq₁)) (centeredCoordinate_eq_of_phase_eq hf'.2 he.2
      (add_left_cancel heq₂))
  rw [hfe] at heq
  exact Prod.ext (add_right_cancel heq) hfe

end
end TiltedIsing.Impl.Transfer
