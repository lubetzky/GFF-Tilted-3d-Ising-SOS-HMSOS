-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PhysicalSosExcess
import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Periods of the complete physical SOS sorting history.
Expose the finite-slab realization of any unrestricted
periodic height, and derive the period identities of both sorted stages.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer.SosSorting
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Tetris

private theorem physicalHeight_shift₁ (n Θ₁ Θ₂ : ℕ+) (H : ℤ × ℤ → ℤ)
    (hH : H ∈ fGamma n Θ₁ Θ₂) (x y k : ℤ) :
    H (x + k * (n : ℕ), y) = H (x, y) - k * (Θ₁ : ℕ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hp := (hH (x + k * (n : ℕ), y)).1
      have heq : x + (k + 1) * (n : ℕ) = x + k * (n : ℕ) + (n : ℕ) := by ring
      rw [heq, hp, ih]
      ring
  | pred k ih =>
      have hp := (hH (x - (k + 1) * (n : ℕ), y)).1
      have heq : x - (k + 1) * (n : ℕ) + (n : ℕ) =
          x - k * (n : ℕ) := by ring
      rw [heq] at hp
      have ih' : H (x - k * (n : ℕ), y) = H (x, y) + k * (Θ₁ : ℕ) := by
        convert ih using 1 <;> push_cast <;> ring
      rw [ih'] at hp
      have hv : H (x - (k + 1) * (n : ℕ), y) =
          H (x, y) + (k + 1) * (Θ₁ : ℕ) := by nlinarith [hp]
      have harg : x + (-↑k - 1) * (n : ℕ) =
          x - (k + 1) * (n : ℕ) := by push_cast; ring_nf
      rw [harg]
      convert hv using 1 <;> push_cast <;> ring_nf

private theorem physicalHeight_shift₂ (n Θ₁ Θ₂ : ℕ+) (H : ℤ × ℤ → ℤ)
    (hH : H ∈ fGamma n Θ₁ Θ₂) (x y k : ℤ) :
    H (x, y + k * (n : ℕ)) = H (x, y) - k * (Θ₂ : ℕ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hp := (hH (x, y + k * (n : ℕ))).2
      have heq : y + (k + 1) * (n : ℕ) = y + k * (n : ℕ) + (n : ℕ) := by ring
      rw [heq, hp, ih]
      ring
  | pred k ih =>
      have hp := (hH (x, y - (k + 1) * (n : ℕ))).2
      have heq : y - (k + 1) * (n : ℕ) + (n : ℕ) =
          y - k * (n : ℕ) := by ring
      rw [heq] at hp
      have ih' : H (x, y - k * (n : ℕ)) = H (x, y) + k * (Θ₂ : ℕ) := by
        convert ih using 1 <;> push_cast <;> ring
      rw [ih'] at hp
      have hv : H (x, y - (k + 1) * (n : ℕ)) =
          H (x, y) + (k + 1) * (Θ₂ : ℕ) := by nlinarith [hp]
      have harg : y + (-↑k - 1) * (n : ℕ) =
          y - (k + 1) * (n : ℕ) := by push_cast; ring_nf
      rw [harg]
      convert hv using 1 <;> push_cast <;> ring_nf

/-- Every physical periodic height is contained in some finite tilted slab. The cutoff is chosen
from the finite set of values on one fundamental square; it is not a source hypothesis. -/
private theorem fGamma_mem_tiltedConfigs_exists (n Θ₁ Θ₂ : ℕ+)
    (H : ℤ × ℤ → ℤ) (hH : H ∈ fGamma n Θ₁ Θ₂) :
    ∃ M : ℕ,
      occupiedCubeConfiguration H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  classical
  let N : ℤ := (n : ℕ)
  let B : ℤ := ∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
    |H (((x.val : ℕ) : ℤ), ((y.val : ℕ) : ℤ))|
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
  have hNreal : (N : ℝ) = (n : ℕ) := by
    norm_cast
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let S : ℤ := (Θ₁ : ℕ) + (Θ₂ : ℕ)
  let R : ℤ := B + 2 * S + 2
  have hR : 0 ≤ R := by dsimp [R, S]; positivity
  let M : ℕ := R.toNat
  have hM : (M : ℤ) = R := by
    dsimp [M]
    exact Int.toNat_of_nonneg hR
  have hMreal : (M : ℝ) = (B : ℝ) + 2 * (S : ℝ) + 2 := by
    rw [show (M : ℝ) = ((M : ℤ) : ℝ) by norm_cast, hM]
    change ((R : ℤ) : ℝ) = _
    norm_cast
  have hSnon : (0 : ℝ) ≤ (S : ℝ) := by dsimp [S]; positivity
  have hSreal : (S : ℝ) = (Θ₁ : ℕ) + (Θ₂ : ℕ) := by
    dsimp [S]
    norm_cast
  have hnreal : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hperiod₁ (x y k : ℤ) :
      H (x + k * N, y) = H (x, y) - k * (Θ₁ : ℕ) := by
    simpa [N] using physicalHeight_shift₁ n Θ₁ Θ₂ H hH x y k
  have hperiod₂ (x y k : ℤ) :
      H (x, y + k * N) = H (x, y) - k * (Θ₂ : ℕ) := by
    simpa [N] using physicalHeight_shift₂ n Θ₁ Θ₂ H hH x y k
  have hdev (x y : ℤ) :
      -(B : ℝ) ≤ (H (x,y) : ℝ) +
          ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ) ∧
        (H (x,y) : ℝ) +
          ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ) ≤ (B : ℝ) + (S : ℝ) := by
    let rx := x % N
    let qx := x / N
    let ry := y % N
    let qy := y / N
    have hrx0 : 0 ≤ rx := by dsimp [rx]; exact Int.emod_nonneg _ hN.ne'
    have hrxN : rx < N := by dsimp [rx]; exact Int.emod_lt_of_pos _ hN
    have hry0 : 0 ≤ ry := by dsimp [ry]; exact Int.emod_nonneg _ hN.ne'
    have hryN : ry < N := by dsimp [ry]; exact Int.emod_lt_of_pos _ hN
    have hxrep : x = rx + qx * N := by
      dsimp [rx, qx]
      simpa [Int.mul_comm] using (Int.emod_add_mul_ediv x N).symm
    have hyrep : y = ry + qy * N := by
      dsimp [ry, qy]
      simpa [Int.mul_comm] using (Int.emod_add_mul_ediv y N).symm
    let fx : Fin (n : ℕ) := ⟨rx.toNat, by
      have : (rx.toNat : ℤ) = rx := Int.toNat_of_nonneg hrx0
      have hlt : (rx.toNat : ℤ) < (n : ℕ) := by simpa [N, this] using hrxN
      exact_mod_cast hlt⟩
    let fy : Fin (n : ℕ) := ⟨ry.toNat, by
      have : (ry.toNat : ℤ) = ry := Int.toNat_of_nonneg hry0
      have hlt : (ry.toNat : ℤ) < (n : ℕ) := by simpa [N, this] using hryN
      exact_mod_cast hlt⟩
    have hfx : ((fx.val : ℕ) : ℤ) = rx := by
      dsimp [fx]
      exact Int.toNat_of_nonneg hrx0
    have hfy : ((fy.val : ℕ) : ℤ) = ry := by
      dsimp [fy]
      exact Int.toNat_of_nonneg hry0
    have hinner : |H (rx, ry)| ≤
        ∑ y' : Fin (n : ℕ), |H (((fx.val : ℕ) : ℤ), ((y'.val : ℕ) : ℤ))| := by
      rw [← hfx, ← hfy]
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun y' : Fin (n : ℕ) =>
          |H (((fx.val : ℕ) : ℤ), ((y'.val : ℕ) : ℤ))|)
        (fun y' hy' => abs_nonneg _) (Finset.mem_univ fy)
    have houter :
        (∑ y' : Fin (n : ℕ), |H (((fx.val : ℕ) : ℤ), ((y'.val : ℕ) : ℤ))|) ≤ B := by
      dsimp [B]
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun x' : Fin (n : ℕ) =>
          ∑ y' : Fin (n : ℕ), |H (((x'.val : ℕ) : ℤ), ((y'.val : ℕ) : ℤ))|)
        (fun x' hx' => Finset.sum_nonneg fun y' hy' => abs_nonneg _)
        (Finset.mem_univ fx)
    have hres : |H (rx, ry)| ≤ B := hinner.trans houter
    have hval : H (x,y) = H (rx,ry) - qx * (Θ₁ : ℕ) - qy * (Θ₂ : ℕ) := by
      rw [show y = ry + qy * N by exact hyrep]
      rw [show x = rx + qx * N by exact hxrep]
      rw [hperiod₂ (rx + qx * N) ry qy, hperiod₁ rx ry qx]
    have hdevEq :
        (H (x,y) : ℝ) + ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ) =
        (H (rx,ry) : ℝ) + ((Θ₁ : ℕ) : ℝ) * (rx : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) * (ry : ℝ) / (n : ℕ) := by
      rw [hval, hxrep, hyrep]
      push_cast
      rw [hNreal]
      field_simp [hnreal.ne']
      ring_nf
    have hrx0R : (0 : ℝ) ≤ (rx : ℝ) := by exact_mod_cast hrx0
    have hry0R : (0 : ℝ) ≤ (ry : ℝ) := by exact_mod_cast hry0
    have hrxNR : (rx : ℝ) < (n : ℕ) := by
      exact_mod_cast (show rx < N by simpa [N] using hrxN)
    have hryNR : (ry : ℝ) < (n : ℕ) := by
      exact_mod_cast (show ry < N by simpa [N] using hryN)
    have ht₁non : 0 ≤ ((Θ₁ : ℕ) : ℝ) * (rx : ℝ) / (n : ℕ) := by positivity
    have ht₂non : 0 ≤ ((Θ₂ : ℕ) : ℝ) * (ry : ℝ) / (n : ℕ) := by positivity
    have ht₁le : ((Θ₁ : ℕ) : ℝ) * (rx : ℝ) / (n : ℕ) ≤ (Θ₁ : ℕ) := by
      rw [div_le_iff₀ hnreal]
      change ((Θ₁ : ℕ) : ℝ) * (rx : ℝ) ≤
        ((Θ₁ : ℕ) : ℝ) * ((n : ℕ) : ℝ)
      exact mul_le_mul_of_nonneg_left (le_of_lt hrxNR)
        (show (0 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) by positivity)
    have ht₂le : ((Θ₂ : ℕ) : ℝ) * (ry : ℝ) / (n : ℕ) ≤ (Θ₂ : ℕ) := by
      rw [div_le_iff₀ hnreal]
      change ((Θ₂ : ℕ) : ℝ) * (ry : ℝ) ≤
        ((Θ₂ : ℕ) : ℝ) * ((n : ℕ) : ℝ)
      exact mul_le_mul_of_nonneg_left (le_of_lt hryNR)
        (show (0 : ℝ) ≤ ((Θ₂ : ℕ) : ℝ) by positivity)
    have hresR : -(B : ℝ) ≤ (H (rx,ry) : ℝ) ∧
        (H (rx,ry) : ℝ) ≤ (B : ℝ) := by
      have hres' : |(H (rx,ry) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hres
      rw [abs_le] at hres'
      exact hres'
    rw [hdevEq]
    constructor
    · linarith [hresR.1, ht₁non, ht₂non]
    · rw [hSreal]
      linarith [hresR.2, ht₁le, ht₂le]
  have hperiodcfg (c : ℤ × ℤ × ℤ) :
      occupiedCubeConfiguration H
        (c.1 + (n : ℕ), c.2.1, c.2.2 - (Θ₁ : ℕ)) =
          occupiedCubeConfiguration H c ∧
      occupiedCubeConfiguration H
        (c.1, c.2.1 + (n : ℕ), c.2.2 - (Θ₂ : ℕ)) =
          occupiedCubeConfiguration H c := by
    rcases c with ⟨x,y,z⟩
    constructor
    · change decide (z - (Θ₁ : ℕ) < H (x + (n : ℕ), y)) =
        decide (z < H (x,y))
      rw [(hH (x,y)).1]
      exact Bool.decide_congr (by omega)
    · change decide (z - (Θ₂ : ℕ) < H (x, y + (n : ℕ))) =
        decide (z < H (x,y))
      rw [(hH (x,y)).2]
      exact Bool.decide_congr (by omega)
  refine ⟨M, ?_⟩
  refine ⟨hperiodcfg, ?_, ?_⟩
  · intro c hc
    rcases c with ⟨x,y,z⟩
    change decide (z < H (x,y)) = true
    apply decide_eq_true
    let X : ℝ := ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
      ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ)
    let E : ℝ := (H (x,y) : ℝ) + X
    have hE := hdev x y
    have hElo : -(B : ℝ) ≤ E := by simpa [E, X, add_assoc, add_comm, add_left_comm] using hE.1
    have hSplane :
        ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1/2) +
          ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1/2)) / (n : ℕ)) =
        X + (S : ℝ) / (2 * (n : ℕ)) := by
      rw [hSreal]
      dsimp [X]
      field_simp [hnreal.ne']
      ring_nf
    have hSn : 0 ≤ (S : ℝ) / (2 * (n : ℕ)) :=
      div_nonneg hSnon (by positivity)
    have hMge : (B : ℝ) ≤ (M : ℝ) := by rw [hMreal]; linarith [hSnon]
    unfold TiltedIsing.InBottomSlab at hc
    rw [hSplane] at hc
    dsimp [X, E] at hElo
    have hzh : (z : ℝ) < (H (x,y) : ℝ) := by
      linarith [hc, hElo, hMge, hSn]
    exact_mod_cast hzh
  · intro c hc
    rcases c with ⟨x,y,z⟩
    change decide (z < H (x,y)) = false
    apply decide_eq_false_iff_not.mpr
    let X : ℝ := ((Θ₁ : ℕ) : ℝ) * (x : ℝ) / (n : ℕ) +
      ((Θ₂ : ℕ) : ℝ) * (y : ℝ) / (n : ℕ)
    let E : ℝ := (H (x,y) : ℝ) + X
    have hE := hdev x y
    have hEhi : E ≤ (B : ℝ) + (S : ℝ) := by
      simpa [E, X, add_assoc, add_comm, add_left_comm] using hE.2
    have hSplane :
        ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1/2) +
          ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1/2)) / (n : ℕ)) =
        X + (S : ℝ) / (2 * (n : ℕ)) := by
      rw [hSreal]
      dsimp [X]
      field_simp [hnreal.ne']
      ring_nf
    have hSupper : (S : ℝ) / (2 * (n : ℕ)) ≤ (S : ℝ) / 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
      have hden : (2 : ℝ) ≤ 2 * (n : ℕ) := by nlinarith
      exact div_le_div_of_nonneg_left hSnon (by positivity) hden
    have hMlarge : (B : ℝ) + (S : ℝ) ≤ (M : ℝ) -
        (S : ℝ) / (2 * (n : ℕ)) - 1/2 := by
      rw [hMreal]
      have hθ₁ : (1 : ℝ) ≤ (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
      have hθ₂ : (1 : ℝ) ≤ (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
      have hSge : (2 : ℝ) ≤ (S : ℝ) := by rw [hSreal]; linarith
      rw [hSreal] at hSupper ⊢
      linarith [hSupper]
    unfold TiltedIsing.InTopSlab at hc
    rw [hSplane] at hc
    dsimp [X, E] at hEhi
    intro hocc
    have hnot : ¬ z < H (x,y) := by
      have hzlower : (B : ℝ) + (S : ℝ) - X < (z : ℝ) := by linarith [hMlarge]
      have hheight : (H (x,y) : ℝ) ≤ (B : ℝ) + (S : ℝ) - X := by linarith
      have hzh : (H (x,y) : ℝ) < (z : ℝ) := lt_of_le_of_lt hheight hzlower
      exact not_lt.mpr (by exact_mod_cast le_of_lt hzh)
    exact hnot hocc

private theorem height_eq_of_shifted_cut {a b d : ℤ}
    (h : ∀ z : ℤ, decide (z - d < a) = decide (z < b)) : a = b - d := by
  have h0 := h b
  have h1 := h (b - 1)
  have hleft : a ≤ b - d := by
    by_contra hn
    have hlt : b - d < a := lt_of_not_ge hn
    have ht : decide (b - d < a) = true := decide_eq_true hlt
    rw [h0] at ht
    simp at ht
  have hright : b - d ≤ a := by
    have ht : decide (b - 1 - d < a) = true := by
      have hR : decide (b - 1 < b) = true := decide_eq_true (by omega)
      rw [hR] at h1
      exact h1
    have hlt : b - 1 - d < a := of_decide_eq_true ht
    omega
  omega

private theorem columnHeight_mem_fGamma_of_graph_periodic (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) :
    TiltedIsing.columnHeight σ ∈ fGamma n Θ₁ Θ₂ := by
  intro x
  constructor
  · apply height_eq_of_shifted_cut
    intro z
    have hp := (hσ.1 (x.1, x.2, z)).1
    change σ (x.1 + (n : ℕ), x.2, z - (Θ₁ : ℕ)) =
      σ (x.1, x.2, z) at hp
    calc
      decide (z - (Θ₁ : ℕ) < TiltedIsing.columnHeight σ (x.1 + (n : ℕ), x.2)) =
          σ (x.1 + (n : ℕ), x.2, z - (Θ₁ : ℕ)) :=
            (hgraph (x.1 + (n : ℕ), x.2) (z - (Θ₁ : ℕ))).symm
      _ = σ (x.1, x.2, z) := hp
      _ = decide (z < TiltedIsing.columnHeight σ x) := hgraph x z
  · apply height_eq_of_shifted_cut
    intro z
    have hp := (hσ.1 (x.1, x.2, z)).2
    change σ (x.1, x.2 + (n : ℕ), z - (Θ₂ : ℕ)) =
      σ (x.1, x.2, z) at hp
    calc
      decide (z - (Θ₂ : ℕ) < TiltedIsing.columnHeight σ (x.1, x.2 + (n : ℕ))) =
          σ (x.1, x.2 + (n : ℕ), z - (Θ₂ : ℕ)) :=
            (hgraph (x.1, x.2 + (n : ℕ)) (z - (Θ₂ : ℕ))).symm
      _ = σ (x.1, x.2, z) := hp
      _ = decide (z < TiltedIsing.columnHeight σ x) := hgraph x z

private theorem graph_of_vertical_antitone (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hantiω : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hmono (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hantiω rfl
  have heval := congrFun heq z
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using heval

private theorem columnHeight_antitone_of_graph (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ)
    (hmono₀ : AntitoneIn 0 σ) (hmono₁ : AntitoneIn 1 σ) :
    (∀ x, TiltedIsing.columnHeight σ (x.1 + 1, x.2) ≤
      TiltedIsing.columnHeight σ x) ∧
    (∀ x, TiltedIsing.columnHeight σ (x.1, x.2 + 1) ≤
      TiltedIsing.columnHeight σ x) := by
  constructor
  · intro x
    let a := TiltedIsing.columnHeight σ x
    let b := TiltedIsing.columnHeight σ (x.1 + 1, x.2)
    by_contra hn
    have hab : a < b := by dsimp [a, b] at hn ⊢; omega
    have hstep := hmono₀ (x.1, x.2, a)
    change σ (x.1 + 1, x.2, a) ≤ σ (x.1, x.2, a) at hstep
    have hleft : σ (x.1, x.2, a) = false := by
      rw [hgraph x a]
      simp [a]
    have hright : σ (x.1 + 1, x.2, a) = true := by
      rw [hgraph (x.1 + 1, x.2) a]
      simp [b, hab]
    rw [hleft, hright] at hstep
    have hbad : ¬ (true : Bool) ≤ false := by decide
    exact hbad hstep
  · intro x
    let a := TiltedIsing.columnHeight σ x
    let b := TiltedIsing.columnHeight σ (x.1, x.2 + 1)
    by_contra hn
    have hab : a < b := by dsimp [a, b] at hn ⊢; omega
    have hstep := hmono₁ (x.1, x.2, a)
    change σ (x.1, x.2 + 1, a) ≤ σ (x.1, x.2, a) at hstep
    have hleft : σ (x.1, x.2, a) = false := by
      rw [hgraph x a]
      simp [a]
    have hright : σ (x.1, x.2 + 1, a) = true := by
      rw [hgraph (x.1, x.2 + 1) a]
      simp [b, hab]
    rw [hleft, hright] at hstep
    have hbad : ¬ (true : Bool) ≤ false := by decide
    exact hbad hstep

theorem physicalSosSortedStages (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂) :
    physicalSosT2Height S ∈ fGamma n Θ₁ Θ₂ ∧
      physicalSosT1Height (physicalSosT2Height S) ∈ fGamma n Θ₁ Θ₂ ∧
      physicalSosMonotone (physicalSosT1Height (physicalSosT2Height S)) := by
  obtain ⟨M, hcfg⟩ := fGamma_mem_tiltedConfigs_exists n Θ₁ Θ₂ S hS
  let σ := occupiedCubeConfiguration S
  let Hcfg := tetris 1 (tetris 2 σ)
  let φcfg := tetris 0 Hcfg
  have hsorted := successive_images_periodic n Θ₁ Θ₂ M σ hcfg
  have hHcfg : Hcfg ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    dsimp [Hcfg, σ]
    exact hsorted.2.1.1
  have hHgraph : IsGraphConfiguration Hcfg := by
    dsimp [Hcfg, σ]
    exact hsorted.2.2.2.2.1.1
  have hHperiod := columnHeight_mem_fGamma_of_graph_periodic
    n Θ₁ Θ₂ M Hcfg hHcfg hHgraph
  have hφcfg : φcfg ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    dsimp [φcfg, Hcfg, σ]
    exact hsorted.2.2.1.1
  have hφmono : IsMonotoneSurface φcfg := by
    dsimp [φcfg, Hcfg, σ]
    exact hsorted.2.2.2.2.2.1
  have hφends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φcfg hφcfg 2
  have hφgraph : IsGraphConfiguration φcfg :=
    graph_of_vertical_antitone φcfg hφends hφmono.2.2
  have hφperiod := columnHeight_mem_fGamma_of_graph_periodic
    n Θ₁ Θ₂ M φcfg hφcfg hφgraph
  have hφdecreasing := columnHeight_antitone_of_graph
    φcfg hφgraph hφmono.1 hφmono.2.1
  have hHconfig : occupiedCubeConfiguration (TiltedIsing.columnHeight Hcfg) = Hcfg := by
    funext c
    rcases c with ⟨x, y, z⟩
    exact (hHgraph (x, y) z).symm
  have hφconfig :
      tetris 0 (occupiedCubeConfiguration (TiltedIsing.columnHeight Hcfg)) = φcfg := by
    rw [hHconfig]
  constructor
  · simpa [physicalSosT2Height, Hcfg, σ] using hHperiod
  constructor
  · simpa [physicalSosT1Height, physicalSosT2Height, Hcfg, σ, hφconfig] using hφperiod
  · have hmon : physicalSosMonotone (TiltedIsing.columnHeight φcfg) := by
      simpa [physicalSosMonotone] using hφdecreasing
    simpa [physicalSosT1Height, physicalSosT2Height, Hcfg, σ, hφconfig] using hmon

/-- Every unrooted periodic SOS height has a finite-slab realization; the slab
is derived from the height, rather than assumed. -/
theorem physicalSosSlab (n Θ₁ Θ₂ : ℕ+) (S : ℤ × ℤ → ℤ)
    (hS : S ∈ fGamma n Θ₁ Θ₂) :
    ∃ M : ℕ, occupiedCubeConfiguration S ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
  fGamma_mem_tiltedConfigs_exists n Θ₁ Θ₂ S hS

/-- The physical height functions reconstruct precisely the sorted spin surfaces,
not merely surfaces with the same periods. -/
theorem physicalSosSorting_configurations (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂) :
    occupiedCubeConfiguration (physicalSosT2Height S) =
        tetris 1 (occupiedCubeConfiguration S) ∧
      occupiedCubeConfiguration (physicalSosT1Height (physicalSosT2Height S)) =
        tetris 0 (tetris 1 (occupiedCubeConfiguration S)) := by
  obtain ⟨M,hcfg⟩ := physicalSosSlab n Θ₁ Θ₂ S hS
  let σ := occupiedCubeConfiguration S
  have hanti : AntitoneIn 2 σ := by
    intro c
    change decide (c.2.2 + 1 < S (c.1,c.2.1)) ≤ decide (c.2.2 < S (c.1,c.2.1))
    by_cases hh : c.2.2 + 1 < S (c.1,c.2.1)
    · simp [hh, show c.2.2 < S (c.1,c.2.1) by omega]
    · simp [hh]
  have hfix := tetris_eq_self_of_antitone 2 σ
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hcfg 2) hanti
  have hs := successive_images_periodic n Θ₁ Θ₂ M σ hcfg
  rw [hfix] at hs
  have hg := hs.2.2.2.2.1.1
  have hgraph : occupiedCubeConfiguration (physicalSosT2Height S) = tetris 1 σ := by
    funext c
    change decide (c.2.2 < TiltedIsing.columnHeight (tetris 1 (tetris 2 σ))
      (c.1,c.2.1)) = tetris 1 σ c
    rw [hfix]
    exact (hg (c.1,c.2.1) c.2.2).symm
  refine ⟨hgraph, ?_⟩
  have hm := hs.2.2.2.2.2.1
  have hgφ := graph_of_vertical_antitone (tetris 0 (tetris 1 σ))
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M _ hs.2.2.1.1 2) hm.2.2
  funext c
  change decide (c.2.2 < TiltedIsing.columnHeight
    (tetris 0 (occupiedCubeConfiguration (physicalSosT2Height S))) (c.1,c.2.1)) = _
  rw [hgraph]
  exact (hgφ (c.1,c.2.1) c.2.2).symm

end TiltedIsing.Impl.Transfer.SosSorting
