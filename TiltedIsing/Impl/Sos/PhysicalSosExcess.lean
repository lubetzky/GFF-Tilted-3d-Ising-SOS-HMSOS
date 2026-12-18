-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingClasses
public import TiltedIsing.Impl.Transfer.RootingUniqueLiftBijection
public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Tetris.DotArrow

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Tetris

/-- Area of the graph of a periodic SOS height in one cell: one horizontal plaquette per
transverse site plus the vertical plaquettes counted by `sosEnergy`. -/
def physicalSosArea (n : ℕ+) (S : ℤ × ℤ → ℤ) : ℤ :=
  ((n : ℕ) ^ 2 : ℤ) + TiltedIsing.sosEnergy n S

/-- The monotone reference area `N₀=n²+n(Θ₁+Θ₂)` in the physical SOS sector. -/
def physicalSosReferenceArea (n Θ₁ Θ₂ : ℕ+) : ℤ :=
  ((n : ℕ) ^ 2 : ℤ) + ((n : ℕ) : ℤ) * (Θ₁ : ℕ) +
    ((n : ℕ) : ℤ) * (Θ₂ : ℕ)

/-- The first physical SOS sorting step `T₂` is direction-1 Tetris sorting of the graph
configuration (eq. (6.27) [`eq:physical-sos-excess`]). -/
noncomputable def physicalSosT2Height (S : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  TiltedIsing.columnHeight
    (tetris 1 (tetris 2 (occupiedCubeConfiguration S)))

/-- The second physical SOS sorting step `T₁` is direction-0 Tetris sorting of the intermediate
graph (eq. (6.27) [`eq:physical-sos-excess`]). -/
noncomputable def physicalSosT1Height (H : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  TiltedIsing.columnHeight (tetris 0 (occupiedCubeConfiguration H))

/-- The stage-2 area drop `E₂(S;H)=A(S)-A(H)` (eq. (6.27) [`eq:physical-sos-excess`]). -/
def physicalSosE2 (n : ℕ+) (S H : ℤ × ℤ → ℤ) : ℤ :=
  physicalSosArea n S - physicalSosArea n H

/-- The stage-1 area drop `E₁(H;φ)=A(H)-A(φ)` (eq. (6.27) [`eq:physical-sos-excess`]). -/
def physicalSosE1 (n : ℕ+) (H φ : ℤ × ℤ → ℤ) : ℤ :=
  physicalSosArea n H - physicalSosArea n φ

/-- Global monotonicity of a height in the two transverse coordinate directions, as used for the
zero-excess characterization. -/
def physicalSosMonotone (S : ℤ × ℤ → ℤ) : Prop :=
  (∀ x, S (x.1 + 1, x.2) ≤ S x) ∧ (∀ x, S (x.1, x.2 + 1) ≤ S x)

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

private theorem sos_sum_range_gradient (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring_nf

private theorem physicalSosSignedGradientSums (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂) :
    (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      physicalHmsosGradient S 0 (i, j)) =
        -((n : ℕ) : ℤ) * (Θ₁ : ℕ) ∧
    (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      physicalHmsosGradient S 1 (i, j)) =
        -((n : ℕ) : ℤ) * (Θ₂ : ℕ) := by
  constructor
  · have hline (j : ℕ) :
        (∑ i ∈ Finset.range (n : ℕ), physicalHmsosGradient S 0 (i, j)) =
          -((Θ₁ : ℕ) : ℤ) := by
      have htel := sos_sum_range_gradient
        (fun i : ℕ => S ((i : ℤ), (j : ℤ))) (n : ℕ)
      have hperiod : S (((n : ℕ) : ℤ), (j : ℤ)) =
          S (0, (j : ℤ)) - ((Θ₁ : ℕ) : ℤ) := by
        simpa using (hS (0, (j : ℤ))).1
      calc
        (∑ i ∈ Finset.range (n : ℕ), physicalHmsosGradient S 0 (i, j)) =
            S (((n : ℕ) : ℤ), (j : ℤ)) - S (0, (j : ℤ)) := by
              simpa [physicalHmsosGradient] using htel
        _ = -((Θ₁ : ℕ) : ℤ) := by rw [hperiod]; ring
    calc
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        physicalHmsosGradient S 0 (i, j)) =
          ∑ j ∈ Finset.range (n : ℕ), ∑ i ∈ Finset.range (n : ℕ),
            physicalHmsosGradient S 0 (i, j) := by
              rw [Finset.sum_comm]
      _ = ∑ j ∈ Finset.range (n : ℕ), -((Θ₁ : ℕ) : ℤ) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hline j
      _ = -((n : ℕ) : ℤ) * (Θ₁ : ℕ) := by
            simp [Finset.sum_const, Finset.card_range]
  · have hline (i : ℕ) :
        (∑ j ∈ Finset.range (n : ℕ), physicalHmsosGradient S 1 (i, j)) =
          -((Θ₂ : ℕ) : ℤ) := by
      have htel := sos_sum_range_gradient
        (fun j : ℕ => S ((i : ℤ), (j : ℤ))) (n : ℕ)
      have hperiod : S ((i : ℤ), ((n : ℕ) : ℤ)) =
          S ((i : ℤ), 0) - ((Θ₂ : ℕ) : ℤ) := by
        simpa using (hS ((i : ℤ), 0)).2
      calc
        (∑ j ∈ Finset.range (n : ℕ), physicalHmsosGradient S 1 (i, j)) =
            S ((i : ℤ), ((n : ℕ) : ℤ)) - S ((i : ℤ), 0) := by
              simpa [physicalHmsosGradient] using htel
        _ = -((Θ₂ : ℕ) : ℤ) := by rw [hperiod]; ring
    calc
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        physicalHmsosGradient S 1 (i, j)) =
          ∑ i ∈ Finset.range (n : ℕ), -((Θ₂ : ℕ) : ℤ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hline i
      _ = -((n : ℕ) : ℤ) * (Θ₂ : ℕ) := by
            simp [Finset.sum_const, Finset.card_range]

private theorem physicalSosGradientEnergy_eq_sosEnergy (n : ℕ+)
    (S : ℤ × ℤ → ℤ) :
    (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
      (|physicalHmsosGradient S 0 (i, j)| +
        |physicalHmsosGradient S 1 (i, j)|)) = TiltedIsing.sosEnergy n S := by
  classical
  have hi : Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ) =
      (Finset.range (n : ℕ)).map Nat.castEmbedding := by
    rw [Int.Ico_eq_finset_map]
    ext x
    simp [Function.Embedding.trans_apply]
  unfold TiltedIsing.sosEnergy
  rw [Finset.sum_product, hi]
  simp only [Finset.sum_map]
  simp [physicalHmsosGradient]

/-- The source identity for arbitrary `F_Γ` heights. The two signed gradient sums come from the
two period equations, and `|u|=-u+2u₊` gives the positive-gradient expression. -/
private theorem physicalSosExcess_eq_twice_positive (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ S =
      2 * (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
          physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)))) := by
  have hsigned := physicalSosSignedGradientSums n Θ₁ Θ₂ S hS
  have habs (z : ℤ) : |z| = 2 * physicalHmsosPositivePart z - z := by
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz, physicalHmsosPositivePart, max_eq_left hz]
      ring
    · have hz' : z ≤ 0 := le_of_lt (lt_of_not_ge hz)
      rw [abs_of_nonpos hz', physicalHmsosPositivePart, max_eq_right hz']
      ring
  let P := ∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
    (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
      physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)))
  let G := ∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
    (physicalHmsosGradient S 0 (i, j) + physicalHmsosGradient S 1 (i, j))
  have hterms :
      (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
        (|physicalHmsosGradient S 0 (i, j)| +
          |physicalHmsosGradient S 1 (i, j)|)) = 2 * P - G := by
    have hpoint (i j : ℕ) :
        (|physicalHmsosGradient S 0 (i, j)| +
          |physicalHmsosGradient S 1 (i, j)|) =
        2 * (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
          physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j))) -
            (physicalHmsosGradient S 0 (i, j) +
              physicalHmsosGradient S 1 (i, j)) := by
      rw [habs, habs]
      ring
    calc
      _ = ∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          (2 * (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
            physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j))) -
              (physicalHmsosGradient S 0 (i, j) +
                physicalHmsosGradient S 1 (i, j))) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact hpoint i j
      _ = 2 * P - G := by
            dsimp [P, G]
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hbase := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ S
  rw [← physicalSosGradientEnergy_eq_sosEnergy n S, hterms] at hbase
  have hG : G = -((n : ℕ) : ℤ) *
      ((Θ₁ : ℕ) + (Θ₂ : ℕ)) := by
    calc
      G = (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          physicalHmsosGradient S 0 (i, j)) +
        (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          physicalHmsosGradient S 1 (i, j)) := by
            dsimp [G]
            simp_rw [Finset.sum_add_distrib]
      _ = -((n : ℕ) : ℤ) *
          ((Θ₁ : ℕ) + (Θ₂ : ℕ)) := by
            rw [hsigned.1, hsigned.2]
            push_cast
            ring
  dsimp [P] at hbase ⊢
  rw [hG] at hbase
  linarith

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

private theorem physicalSosArea_sub_reference_eq_excess (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ S =
      physicalSosArea n S - physicalSosReferenceArea n Θ₁ Θ₂ := by
  have hbase := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ S
  unfold physicalSosArea physicalSosReferenceArea
  nlinarith [hbase]

private theorem physicalSosSortedStages (n Θ₁ Θ₂ : ℕ+)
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

private theorem physicalSosGradient_period₁ (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂)
    (i : Fin 2) (x y k : ℤ) :
    physicalHmsosGradient S i (x + k * (n : ℕ), y) =
      physicalHmsosGradient S i (x, y) := by
  fin_cases i
  · change S (x + k * (n : ℕ) + 1, y) - S (x + k * (n : ℕ), y) =
      S (x + 1, y) - S (x, y)
    have h0 := physicalHeight_shift₁ n Θ₁ Θ₂ S hS x y k
    have h1 := physicalHeight_shift₁ n Θ₁ Θ₂ S hS (x + 1) y k
    have harg : x + k * (n : ℕ) + 1 = x + 1 + k * (n : ℕ) := by ring
    rw [harg, h1, h0]
    ring
  · change S (x + k * (n : ℕ), y + 1) - S (x + k * (n : ℕ), y) =
      S (x, y + 1) - S (x, y)
    rw [physicalHeight_shift₁ n Θ₁ Θ₂ S hS x (y + 1) k,
      physicalHeight_shift₁ n Θ₁ Θ₂ S hS x y k]
    ring

private theorem physicalSosGradient_period₂ (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂)
    (i : Fin 2) (x y k : ℤ) :
    physicalHmsosGradient S i (x, y + k * (n : ℕ)) =
      physicalHmsosGradient S i (x, y) := by
  fin_cases i
  · change S (x + 1, y + k * (n : ℕ)) - S (x, y + k * (n : ℕ)) =
      S (x + 1, y) - S (x, y)
    rw [physicalHeight_shift₂ n Θ₁ Θ₂ S hS (x + 1) y k,
      physicalHeight_shift₂ n Θ₁ Θ₂ S hS x y k]
    ring
  · change S (x, y + k * (n : ℕ) + 1) - S (x, y + k * (n : ℕ)) =
      S (x, y + 1) - S (x, y)
    have h0 := physicalHeight_shift₂ n Θ₁ Θ₂ S hS x y k
    have h1 := physicalHeight_shift₂ n Θ₁ Θ₂ S hS x (y + 1) k
    have harg : y + k * (n : ℕ) + 1 = y + 1 + k * (n : ℕ) := by ring
    rw [harg, h1, h0]
    ring

private theorem physicalSosGradient_representative (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂)
    (i : Fin 2) (x y : ℤ) :
    ∃ a b : ℕ, a < n ∧ b < n ∧
      physicalHmsosGradient S i (x, y) =
        physicalHmsosGradient S i ((a : ℤ), (b : ℤ)) := by
  let N : ℤ := (n : ℕ)
  let rx := x % N
  let qx := x / N
  let ry := y % N
  let qy := y / N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast n.pos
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
  let a := rx.toNat
  let b := ry.toNat
  have haCast : (a : ℤ) = rx := by dsimp [a]; exact Int.toNat_of_nonneg hrx0
  have hbCast : (b : ℤ) = ry := by dsimp [b]; exact Int.toNat_of_nonneg hry0
  have ha : a < n := by
    have hlt : (a : ℤ) < (n : ℕ) := by simpa [N, haCast] using hrxN
    exact_mod_cast hlt
  have hb : b < n := by
    have hlt : (b : ℤ) < (n : ℕ) := by simpa [N, hbCast] using hryN
    exact_mod_cast hlt
  have hshift : physicalHmsosGradient S i (x, y) =
      physicalHmsosGradient S i (rx, ry) := by
    rw [hxrep, hyrep]
    rw [physicalSosGradient_period₁ n Θ₁ Θ₂ S hS i rx (ry + qy * N) qx]
    rw [physicalSosGradient_period₂ n Θ₁ Θ₂ S hS i rx ry qy]
  refine ⟨a, b, ha, hb, ?_⟩
  rw [hshift, ← haCast, ← hbCast]

private theorem le_zero_of_max_eq_zero {z : ℤ} (h : max z 0 = 0) : z ≤ 0 := by
  by_contra hn
  have hz : 0 < z := lt_of_not_ge hn
  rw [max_eq_left (le_of_lt hz)] at h
  omega

private theorem physicalSos_gradients_nonpos_on_cell (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hP : (∑ a ∈ Finset.range (n : ℕ), ∑ b ∈ Finset.range (n : ℕ),
      (physicalHmsosPositivePart (physicalHmsosGradient S 0 (a, b)) +
        physicalHmsosPositivePart (physicalHmsosGradient S 1 (a, b)))) = 0) :
    physicalHmsosGradient S 0 (i, j) ≤ 0 ∧
      physicalHmsosGradient S 1 (i, j) ≤ 0 := by
  have hrowNonneg (a : ℕ) :
      0 ≤ ∑ b ∈ Finset.range (n : ℕ),
        (physicalHmsosPositivePart (physicalHmsosGradient S 0 (a, b)) +
          physicalHmsosPositivePart (physicalHmsosGradient S 1 (a, b))) :=
    Finset.sum_nonneg fun b hb => add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hrow :
      (∑ b ∈ Finset.range (n : ℕ),
        (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, b)) +
          physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, b)))) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => hrowNonneg a)).mp hP i
      (Finset.mem_range.mpr hi)
  have hterm :
      physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
        physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun b hb => add_nonneg (le_max_right _ _) (le_max_right _ _))).mp hrow j
        (Finset.mem_range.mpr hj)
  have h0 : physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) = 0 := by
    have hnonneg := le_max_right (physicalHmsosGradient S 0 (i, j)) 0
    have hnonneg' := le_max_right (physicalHmsosGradient S 1 (i, j)) 0
    change max (physicalHmsosGradient S 0 (i, j)) 0 = 0
    change max (physicalHmsosGradient S 0 (i, j)) 0 +
      max (physicalHmsosGradient S 1 (i, j)) 0 = 0 at hterm
    change 0 ≤ max (physicalHmsosGradient S 0 (i, j)) 0 at hnonneg
    change 0 ≤ max (physicalHmsosGradient S 1 (i, j)) 0 at hnonneg'
    nlinarith
  have h1 : physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)) = 0 := by
    have hnonneg := le_max_right (physicalHmsosGradient S 0 (i, j)) 0
    have hnonneg' := le_max_right (physicalHmsosGradient S 1 (i, j)) 0
    change max (physicalHmsosGradient S 1 (i, j)) 0 = 0
    change max (physicalHmsosGradient S 0 (i, j)) 0 +
      max (physicalHmsosGradient S 1 (i, j)) 0 = 0 at hterm
    change 0 ≤ max (physicalHmsosGradient S 0 (i, j)) 0 at hnonneg
    change 0 ≤ max (physicalHmsosGradient S 1 (i, j)) 0 at hnonneg'
    nlinarith
  exact ⟨le_zero_of_max_eq_zero h0, le_zero_of_max_eq_zero h1⟩

private theorem physicalSosExcess_zero_iff_monotone (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂) :
    physicalHmsosExcessEnergy n Θ₁ Θ₂ S = 0 ↔ physicalSosMonotone S := by
  constructor
  · intro hzero
    have hPzero :
        (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
            physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)))) = 0 := by
      have hid := physicalSosExcess_eq_twice_positive n Θ₁ Θ₂ S hS
      rw [hzero] at hid
      linarith
    constructor
    · intro x
      obtain ⟨i, j, hi, hj, hrep⟩ :=
        physicalSosGradient_representative n Θ₁ Θ₂ S hS 0 x.1 x.2
      have hcell := physicalSos_gradients_nonpos_on_cell n Θ₁ Θ₂ S i j hi hj hPzero
      have hg := hcell.1
      rw [← hrep] at hg
      change S (x.1 + 1, x.2) - S x ≤ 0 at hg
      exact sub_nonpos.mp hg
    · intro x
      obtain ⟨i, j, hi, hj, hrep⟩ :=
        physicalSosGradient_representative n Θ₁ Θ₂ S hS 1 x.1 x.2
      have hcell := physicalSos_gradients_nonpos_on_cell n Θ₁ Θ₂ S i j hi hj hPzero
      have hg := hcell.2
      rw [← hrep] at hg
      change S (x.1, x.2 + 1) - S x ≤ 0 at hg
      exact sub_nonpos.mp hg
  · intro hmono
    have hPzero :
        (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
            physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)))) = 0 := by
      have hpoint (i j : ℕ) :
          physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
            physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)) = 0 := by
        have h0 : physicalHmsosGradient S 0 (i, j) ≤ 0 := by
          have hm := hmono.1 ((i : ℤ), (j : ℤ))
          simpa [physicalHmsosGradient] using sub_nonpos.mpr hm
        have h1 : physicalHmsosGradient S 1 (i, j) ≤ 0 := by
          have hm := hmono.2 ((i : ℤ), (j : ℤ))
          simpa [physicalHmsosGradient] using sub_nonpos.mpr hm
        simp [physicalHmsosPositivePart, max_eq_right h0, max_eq_right h1]
      simp_rw [hpoint]
      simp
    rw [physicalSosExcess_eq_twice_positive n Θ₁ Θ₂ S hS, hPzero]
    simp

/-- Source node `eq:physical-sos-excess`. The height
images are the actual Tetris sorting outputs; their stage energies are the corresponding area
drops. -/
theorem eq_physical_sos_excess (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂) :
    let H := physicalSosT2Height S
    let φ := physicalSosT1Height H
    physicalHmsosExcessEnergy n Θ₁ Θ₂ S =
        physicalSosArea n S - physicalSosReferenceArea n Θ₁ Θ₂ ∧
      physicalHmsosExcessEnergy n Θ₁ Θ₂ S =
        2 * (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
            physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)))) ∧
      physicalHmsosExcessEnergy n Θ₁ Θ₂ S =
        physicalSosE2 n S H + physicalSosE1 n H φ ∧
      (physicalHmsosExcessEnergy n Θ₁ Θ₂ S = 0 ↔ physicalSosMonotone S) := by
  let H := physicalSosT2Height S
  let φ := physicalSosT1Height H
  have hstages := physicalSosSortedStages n Θ₁ Θ₂ S hS
  have hareaS := physicalSosArea_sub_reference_eq_excess n Θ₁ Θ₂ S
  have hareaφ := physicalSosArea_sub_reference_eq_excess n Θ₁ Θ₂ φ
  have hzeroφ := physicalSosExcess_zero_iff_monotone n Θ₁ Θ₂ φ hstages.2.1
  have hφarea : physicalSosArea n φ = physicalSosReferenceArea n Θ₁ Θ₂ := by
    have hz := hzeroφ.mpr hstages.2.2
    rw [hareaφ] at hz
    omega
  have htelescoping :
      physicalSosArea n S - physicalSosReferenceArea n Θ₁ Θ₂ =
        physicalSosE2 n S H + physicalSosE1 n H φ := by
    dsimp [physicalSosE2, physicalSosE1]
    rw [hφarea]
    ring
  dsimp [H, φ]
  refine ⟨hareaS, ?_, ?_, ?_⟩
  · exact physicalSosExcess_eq_twice_positive n Θ₁ Θ₂ S hS
  · rw [hareaS]
    exact htelescoping
  · exact physicalSosExcess_zero_iff_monotone n Θ₁ Θ₂ S hS

/- Statement — `eq_physical_sos_excess`

Lean statement verbatim:
`theorem eq_physical_sos_excess (n Θ₁ Θ₂ : ℕ+) (S : ℤ × ℤ → ℤ)
    (hS : S ∈ fGamma n Θ₁ Θ₂) :
    let H := physicalSosT2Height S
    let φ := physicalSosT1Height H
    physicalHmsosExcessEnergy n Θ₁ Θ₂ S =
        physicalSosArea n S - physicalSosReferenceArea n Θ₁ Θ₂ ∧
      physicalHmsosExcessEnergy n Θ₁ Θ₂ S =
        2 * (∑ i ∈ Finset.range (n : ℕ), ∑ j ∈ Finset.range (n : ℕ),
          (physicalHmsosPositivePart (physicalHmsosGradient S 0 (i, j)) +
            physicalHmsosPositivePart (physicalHmsosGradient S 1 (i, j)))) ∧
      physicalHmsosExcessEnergy n Θ₁ Θ₂ S =
        physicalSosE2 n S H + physicalSosE1 n H φ ∧
      (physicalHmsosExcessEnergy n Θ₁ Θ₂ S = 0 ↔ physicalSosMonotone S)`

Source hypothesis `S ∈ F_Γ`: `hS`.
Quantifier “for each S in F_Γ”: universal argument `S` with premise `hS`.
Clause `E_Γ(S)=A(S)-N₀`: first conjunct, with `physicalSosArea` and `physicalSosReferenceArea` encoding A and N₀.
Clause `E_Γ(S)=2∑((∇₁S)₊+(∇₂S)₊)`: second conjunct, using `physicalHmsosGradient` and `physicalHmsosPositivePart`.
Clause `E_Γ(S)=E₂(S;H)+E₁(H;φ)`: third conjunct, with `physicalSosE2`, `physicalSosE1`, H, and φ.
Clause zero excess iff S is monotone: fourth conjunct.
-/

end TiltedIsing.Impl.Transfer

end
