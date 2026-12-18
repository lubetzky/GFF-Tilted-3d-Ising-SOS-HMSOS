-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17TwoBlockGrassmann
public import TiltedIsing.Impl.Reference.GMT17NativeFullCycle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17NativeE1
public import TiltedIsing.External.Defs.GMT17NativeE2
public import TiltedIsing.External.Defs.GMT17NativeFermiPoint
public import TiltedIsing.External.Defs.GMT17NativeFermiPrefactor
public import TiltedIsing.External.Defs.GMT17NativePositionCharacter
public import TiltedIsing.External.Defs.GMT17NativeFermiPhase
public import TiltedIsing.External.Defs.GMT17NativePlaquetteOffset
public import TiltedIsing.External.Defs.GMT17NativeBondDirection
public import TiltedIsing.External.Defs.GMT17NativeTransverseDirection
public import TiltedIsing.External.Defs.GMT17NativeBondPrefactor
public import TiltedIsing.External.Defs.GMT17NativeContourOffset
import Mathlib.Tactic

/-! # Zero-source, mass-zero square plaquette action of GMT17

The regulator is the even antiperiodic square of (6.1). The lattice
variables are represented by four Majorana fields, with the four phases
and prefactors in (2.22). The two length-two contours are grouped using
(2.52). All higher-degree contours from (2.43)–(2.44) are retained. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- The side of the finite antiperiodic square. Sides start at four, so
the nearest-neighbor bonds do not coincide with their reverse. -/
def side (n : ℕ) : ℕ := 2 * (n + 2)

instance sideNeZero (n : ℕ) : NeZero (side n) :=
  ⟨by unfold side; omega⟩

/-- Sites in the centered model, represented in the cell from zero to L − 1. -/
abbrev Site (n : ℕ) := ZMod (side n) × ZMod (side n)

/-- The cardinality of the site space. -/
def siteCount (n : ℕ) : ℕ := (side n) ^ 2

/-- Two Majorana pairs per site in the external block. -/
def pairCount (n : ℕ) : ℕ := 2 * siteCount n

/-- The chosen representative of a finite-lattice site. -/
def liftSite {n : ℕ} (x : Site n) : Position := (x.1.val, x.2.val)

/-- The residue class of an integer point on the finite lattice. -/
def reduceSite (n : ℕ) (x : Position) : Site n := (x.1, x.2)

/-- Boundary condition (11) of §6, antiperiodic in each direction. -/
def seamSign (n : ℕ) (x : Position) : ℂ :=
  if (x.1 / (side n : ℤ) + x.2 / (side n : ℤ)) % 2 = 0 then 1 else -1

/-- Row-major site index. -/
def siteIndex {n : ℕ} (x : Site n) : Fin (siteCount n) :=
  ⟨x.1.val * side n + x.2.val, by
    have h₁ := ZMod.val_lt x.1
    have h₂ := ZMod.val_lt x.2
    have hmul := Nat.mul_le_mul_right (side n) (show x.1.val + 1 ≤ side n by omega)
    unfold siteCount
    rw [pow_two]
    simp only [Nat.add_mul, one_mul] at hmul
    omega⟩

/-- The ordering is by site, then by Majorana labels 1, 2, 3, 4. -/
def fieldPairIndex {n : ℕ} (x : Site n) (γ : Fin 4) : Fin (pairCount n) :=
  ⟨2 * (siteIndex x).val + γ.val / 2, by
    have hx := (siteIndex x).isLt
    have hγ := γ.isLt
    unfold pairCount
    omega⟩

/-- The external Majorana generator index at one site and flavor. -/
def fieldIndex {n : ℕ} (x : Site n) (γ : Fin 4) : Fin (4 * pairCount n) :=
  TwoBlock.phiIdx (fieldPairIndex x γ) (γ.val % 2 == 1)

/-- The massless unphased Majorana generator on the antiperiodic lift. -/
noncomputable def majoranaVector (n : ℕ) (x : Position) (γ : Fin 4) :
    TwoBlock.Gen (pairCount n) :=
  seamSign n x • Pi.single (fieldIndex (reduceSite n x) γ) 1

/-- The original lattice field expressed as the four phased fields in (2.22).
It is a vector in the generator space, before insertion into the algebra. -/
noncomputable def siteVector (n : ℕ) (x : Position) : TwoBlock.Gen (pairCount n) :=
  ∑ γ : Fin 4, (fermiPrefactor γ * fermiPhase γ x) • majoranaVector n x γ

/-- The coupling in (2.43)–(2.44), in the quartic coordinate of (6.50). -/
noncomputable def plaquetteActivity (v : ℝ) : ℂ := -(v : ℂ) / 32

/-- The paper's original coupling, obtained by inverting (6.50) near zero. -/
noncomputable def plaquetteParameter (v : ℝ) : ℝ := Real.log (1 - v / 32)

/-- The quartic coordinate of (6.50) as a function of the paper's coupling. -/
noncomputable def bareCoordinate (coupling : ℝ) : ℝ := -32 * (Real.exp coupling - 1)

theorem bareCoordinate_plaquetteParameter {v : ℝ} (hv : v < 32) :
    bareCoordinate (plaquetteParameter v) = v := by
  rw [bareCoordinate, plaquetteParameter, Real.exp_log (by linarith)]
  ring

/-- The unweighted four-field plaquette at x from (2.52). -/
noncomputable def plaquetteVertex (n : ℕ) (x : Position) : TwoBlock.Alg (pairCount n) :=
  ExteriorAlgebra.ιMulti ℂ 4 (fun i => siteVector n (x + plaquetteOffset i))

/-- The coefficient from (2.46)–(2.48). A proper interval of the row has
one spanning path. For the full periodic row use the connected cyclic
activity, with a contribution from each omitted edge and from the cycle. -/
noncomputable def contourActivity (n k : ℕ) (α : ℂ) : ℂ :=
  if k = side n then fullCycleActivity (side n) α else α ^ (k - 1)

/-- Evaluate the periodic activity in a form convenient for estimates. -/
theorem contourActivity_eq (n k : ℕ) (α : ℂ) :
    contourActivity n k α =
      if k = side n then (side n : ℂ) * α ^ (side n - 1) + α ^ side n
      else α ^ (k - 1) := by
  unfold contourActivity
  rw [fullCycleActivity_eq (show 3 ≤ side n by unfold side; omega)]

/-- A contour of (2.44), with the factors E_b expanded into ordered fields. -/
noncomputable def contourVertex (n : ℕ) (v : ℝ) (horizontal : Bool) (k : ℕ)
    (x : Position) : TwoBlock.Alg (pairCount n) :=
  ((-1 : ℂ) ^ k * contourActivity n k (plaquetteActivity v) * bondPrefactor horizontal ^ k) •
    ExteriorAlgebra.ιMulti ℂ (2 * k) (fun i => siteVector n (x + contourOffset horizontal k i))

/-- A full cyclic row of bonds is the same bond set at each transverse starting
point. Count it at transverse coordinate zero. Shorter contours have their
unique positive transverse start. -/
def countContour {n : ℕ} (horizontal : Bool) (k : ℕ) (x : Site n) : Prop :=
  k < side n ∨ (if horizontal then x.2 else x.1) = 0

instance countContourDecidable {n : ℕ} (horizontal : Bool) (k : ℕ) (x : Site n) :
    Decidable (countContour horizontal k x) := by
  unfold countContour
  infer_instance

/-- All terms of degree at least six in (2.52). The sum is over (2.44)'s
adjacent parallel bond sets. -/
noncomputable def bareHigher (n : ℕ) (v : ℝ) : TwoBlock.Alg (pairCount n) :=
  ∑ horizontal : Bool, ∑ x : Site n, ∑ k ∈ Finset.Icc 3 (side n),
    if countContour horizontal k x then contourVertex n v horizontal k (liftSite x) else 0

/-- Zero-source, mass-zero bare action (2.43)–(2.44) and (2.52). The coefficient
2 is the sum of the two plaquette orientations in the site order of (2.52). -/
noncomputable def barePotential (n : ℕ) (v : ℝ) : TwoBlock.Alg (pairCount n) :=
  (2 * plaquetteActivity v) • (∑ x : Site n, plaquetteVertex n (liftSite x)) + bareHigher n v

/-- The initial covariance normalization of (6.2). -/
def initialZ : ℂ := 1

/-- A homogeneous exterior word contributes only to its own degree. -/
theorem word_coord_eq_zero_of_card_ne {m k : ℕ} (e : Fin k → Gen m)
    (S : Finset (Fin (4 * m))) (hS : S.card ≠ k) :
    (TwoBlock.basis m).coord S (ExteriorAlgebra.ιMulti ℂ k e) = 0 := by
  let W := ExteriorAlgebra.ιMulti ℂ k e
  let a : Fin (4 * m) → ℂ := fun _ => 2
  have hscale : TwoBlock.torus a W = (2 : ℂ) ^ k • W := by
    change ExteriorAlgebra.map (TwoBlock.diagGen a) (ExteriorAlgebra.ιMulti ℂ k e) = _
    rw [ExteriorAlgebra.map_apply_ιMulti]
    have he : TwoBlock.diagGen a ∘ e = fun i => (2 : ℂ) • e i := by
      funext i j
      rfl
    rw [he, AlternatingMap.map_smul_univ]
    simp [W]
  have h := TwoBlock.repr_torus a W S
  rw [hscale, map_smul, Finsupp.smul_apply, Finset.prod_const, smul_eq_mul] at h
  have hne : (2 : ℂ) ^ k ≠ (2 : ℂ) ^ S.card := by
    intro he
    have heR : (2 : ℝ) ^ k = (2 : ℝ) ^ S.card := by exact_mod_cast he
    exact hS ((pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)) heR).symm
  change (TwoBlock.basis m).repr W S = 0
  have hz : ((2 : ℂ) ^ k - (2 : ℂ) ^ S.card) * (TwoBlock.basis m).repr W S = 0 := by
    rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- Bare coefficients in degrees zero through three vanish, in particular
every quadratic coefficient used in (6.17) is zero. -/
theorem barePotential_lowCoord (n : ℕ) (v : ℝ)
    (S : Finset (Fin (4 * pairCount n))) (hS : S.card < 4) :
    (TwoBlock.basis (pairCount n)).coord S (barePotential n v) = 0 := by
  classical
  unfold barePotential bareHigher
  simp only [map_add, map_smul, map_sum, smul_eq_mul]
  have hp (x : Site n) :
      (TwoBlock.basis (pairCount n)).coord S (plaquetteVertex n (liftSite x)) = 0 :=
    word_coord_eq_zero_of_card_ne _ S (by omega)
  simp_rw [hp, Finset.sum_const_zero, mul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro horizontal _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := (Finset.mem_Icc.mp hk).1
  split_ifs with h
  · unfold contourVertex
    rw [map_smul, word_coord_eq_zero_of_card_ne _ S (by omega), smul_zero]
  · exact map_zero _

/-- The initial bare potential vanishes at the free value. -/
theorem barePotential_zero (n : ℕ) : barePotential n 0 = 0 := by
  classical
  have ha : plaquetteActivity 0 = 0 := by simp [plaquetteActivity]
  rw [barePotential, ha, mul_zero, zero_smul, zero_add, bareHigher]
  apply Finset.sum_eq_zero
  intro horizontal _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := (Finset.mem_Icc.mp hk).1
  split_ifs
  · have hside : 3 ≤ side n := by unfold side; omega
    simp [contourVertex, contourActivity_eq, ha, zero_pow (show k - 1 ≠ 0 by omega),
      zero_pow (show side n - 1 ≠ 0 by omega), zero_pow (show side n ≠ 0 by omega)]
  · rfl

end TiltedIsing.Impl.Reference.GMT17Native
