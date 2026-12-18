-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.DotArrow
public import TiltedIsing.Impl.PhaseTree.PeriodicConfiguration
public import TiltedIsing.Impl.Models.Basic

import Mathlib.Tactic

/-!
# The closed-contour gas on a finite tilted cylinder

This encodes the contours and unrestricted gas from §6.6.1 [`sec:ising-bubbles`].
The contour support is represented by its periodic lift to `Bond`; its area is the number of
plaquettes in one period cell.  A filling is a periodic binary function that is false on both
end slabs, so it vanishes outside the finite cylinder and has equal values at its two ends.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

/-- Periodic configurations of a closed contour, zero on both ends of the finite cylinder
(§6.6.1 [`sec:ising-bubbles`]). -/
def IsClosedContourConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (τ : Cube → Bool) : Prop :=
  (∀ c : Cube,
    τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
      τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
  (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c → τ c = false) ∧
  (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c → τ c = false) ∧
  (∀ c d, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M d → τ c = τ d)

/-- The lifted support of a contour: a nonempty, edge-connected disagreement set of a closed
contour configuration (§6.6.1 [`sec:ising-bubbles`]). -/
def IsContourSupport (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : Set Bond) : Prop :=
  ∃ τ : Cube → Bool,
    IsClosedContourConfig n Θ₁ Θ₂ M τ ∧
      disagreementBonds τ = γ ∧ γ.Nonempty ∧
      ∀ b ∈ γ, ∀ b' ∈ γ,
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ τ b b'

/-- The lifted support is periodic under the finite cylinder's period lattice. -/
def IsPeriodInvariantCochain (n Θ₁ Θ₂ : ℕ+) (γ : Set Bond) : Prop :=
  ∀ c i v, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v →
    ((c + v, i) ∈ γ ↔ (c, i) ∈ γ)

/-- The lift has no marked bonds with both endpoints in either exterior end slab. This is the
support condition implicit in a cochain on the finite cylinder `Λ`
(§6.6.1 [`sec:ising-bubbles`]). -/
def IsEndAvoidingCochain (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : Set Bond) : Prop :=
  (∀ c i, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (c + TiltedIsing.unitVec i) → (c, i) ∉ γ) ∧
  (∀ c i, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (c + TiltedIsing.unitVec i) → (c, i) ∉ γ)

/-- The closed-cochain condition: the lift is a cylinder cochain, is supported away from the two
ends, and has even incidence around every elementary primal square. The parity equation uses
the four positively oriented boundary bonds (§6.6.1 [`sec:ising-bubbles`]). -/
def IsClosedPlaquetteCochain (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : Set Bond) : Prop :=
  by
    classical
    exact IsPeriodInvariantCochain n Θ₁ Θ₂ γ ∧ IsEndAvoidingCochain n Θ₁ Θ₂ M γ ∧
      ∀ c i j, i ≠ j →
        (((decide ((c, i) ∈ γ) ^^ decide ((c, j) ∈ γ)) ^^
          (decide ((c + TiltedIsing.unitVec j, i) ∈ γ) ^^
            decide ((c + TiltedIsing.unitVec i, j) ∈ γ))) = false)

/-- Fixed lower and upper cubes on the canonical vertical lattice path between the end slabs. -/
def contourLowerEnd (Θ₁ Θ₂ : ℕ+) (M : ℕ) : Cube :=
  (0, 0, -(M : ℤ) - (Θ₁ : ℕ) - (Θ₂ : ℕ) - 2)

def contourUpperEnd (M : ℕ) : Cube :=
  (0, 0, (M : ℤ) + 1)

/-- The parity of crossings along the canonical vertical path between the two ends is even
(§6.6.1 [`sec:ising-bubbles`]). The integer-line integral records the crossings from
height zero, so equality at the two fixed end heights is precisely zero end parity. -/
def HasZeroEndParity (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : Set Bond) : Prop :=
  by
    classical
    exact TiltedIsing.Impl.lineIntegral (fun z => decide (((0, 0, z), 2) ∈ γ))
        (contourLowerEnd Θ₁ Θ₂ M).2.2 =
      TiltedIsing.Impl.lineIntegral (fun z => decide (((0, 0, z), 2) ∈ γ))
        (contourUpperEnd M).2.2

/-- A genuine closed plaquette cochain with zero parity across the ends, on the finite cylinder
(§6.6.1 [`sec:ising-bubbles`]). The support, square closure, and parity clauses do not
refer to a potential; the equivalence below constructs that potential by path integration. -/
def IsClosedZeroEndCochain (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : Set Bond) : Prop :=
  IsClosedPlaquetteCochain n Θ₁ Θ₂ M γ ∧ HasZeroEndParity n Θ₁ Θ₂ M γ

private theorem contourLowerEnd_inBottomSlab (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (contourLowerEnd Θ₁ Θ₂ M) := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hΘ₁ : (1 : ℝ) ≤ (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have hΘ₂ : (1 : ℝ) ≤ (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  have hsum : (2 : ℝ) ≤ (Θ₁ : ℕ) + (Θ₂ : ℕ) := by linarith
  have hdiv : (((Θ₁ : ℕ) : ℝ) + (Θ₂ : ℕ)) / 2 / (n : ℝ) ≤
      (((Θ₁ : ℕ) : ℝ) + (Θ₂ : ℕ)) / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    have hnonneg : (0 : ℝ) ≤ (((Θ₁ : ℕ) : ℝ) + (Θ₂ : ℕ)) / 2 := by positivity
    nlinarith
  unfold contourLowerEnd TiltedIsing.InBottomSlab
  push_cast
  simp only [zero_add]
  have hnum : ((Θ₁ : ℕ) : ℝ) * (1 / 2) + ((Θ₂ : ℕ) : ℝ) * (1 / 2) =
      (((Θ₁ : ℕ) : ℝ) + (Θ₂ : ℕ)) / 2 := by ring
  rw [hnum]
  nlinarith [hdiv, hsum]

private theorem cube_step_le (c : Cube) (i : Fin 3) :
    c ≤ c + TiltedIsing.unitVec i := by
  fin_cases i <;> simp [TiltedIsing.unitVec, Prod.le_def]

private theorem periodic_add_local (τ : Cube → Bool) {v w : Cube}
    (hv : Function.Periodic τ v) (hw : Function.Periodic τ w) :
    Function.Periodic τ (v + w) := by
  intro c
  calc
    τ (c + (v + w)) = τ ((c + w) + v) := by congr 1 <;> abel
    _ = τ (c + w) := hv (c + w)
    _ = τ c := hw c

private theorem closedContourConfig_periodic (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (v : Cube) (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    Function.Periodic τ v := by
  rcases hv with ⟨a, b, rfl⟩
  let g₁ : Cube := ((n : ℕ), 0, -(Θ₁ : ℕ))
  let g₂ : Cube := (0, (n : ℕ), -(Θ₂ : ℕ))
  have hp₁ : Function.Periodic τ g₁ := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [g₁, sub_eq_add_neg] using (hτ.1 (x, y, z)).1
  have hp₂ : Function.Periodic τ g₂ := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [g₂, sub_eq_add_neg] using (hτ.1 (x, y, z)).2
  have hrepr : (a * ((n : ℕ) : ℤ), b * ((n : ℕ) : ℤ),
      -(a * ((Θ₁ : ℕ) : ℤ)) - b * ((Θ₂ : ℕ) : ℤ)) = a • g₁ + b • g₂ := by
    ext <;> simp [g₁, g₂, Prod.smul_def] <;> ring
  rw [hrepr]
  exact periodic_add_local τ (hp₁.zsmul a) (hp₂.zsmul b)

private theorem boolDecide_ne_eq_xor (a b : Bool) : decide (a ≠ b) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem natIntegral_false : ∀ m : ℕ,
    TiltedIsing.Impl.natIntegral (fun _ : ℕ => false) m = false := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp [TiltedIsing.Impl.natIntegral, ih]

private theorem lineIntegral_false (z : ℤ) :
    TiltedIsing.Impl.lineIntegral (fun _ : ℤ => false) z = false := by
  cases z with
  | ofNat m => exact natIntegral_false m
  | negSucc m => simpa [TiltedIsing.Impl.lineIntegral] using natIntegral_false (m + 1)

private theorem lineIntegral_eq_xor_of_step (g f : ℤ → Bool)
    (hstep : ∀ z, Bool.xor (g z) false = Bool.xor (f z) (f (z + 1)))
    (z : ℤ) :
    TiltedIsing.Impl.lineIntegral g z = Bool.xor (f 0) (f z) := by
  have h := TiltedIsing.Impl.lineIntegral_difference g (fun _ => false) f hstep z
  cases hgz : TiltedIsing.Impl.lineIntegral g z <;> cases h₀ : f 0 <;>
    cases hz : f z <;> simp_all [lineIntegral_false]

private theorem contourUpperEnd_inTopSlab (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M (contourUpperEnd M) := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hΘ₁ : (0 : ℝ) ≤ (Θ₁ : ℕ) := by positivity
  have hΘ₂ : (0 : ℝ) ≤ (Θ₂ : ℕ) := by positivity
  have hratio : (0 : ℝ) ≤
      (((Θ₁ : ℕ) : ℝ) * (1 / 2) + ((Θ₂ : ℕ) : ℝ) * (1 / 2)) /
        ((n : ℕ) : ℝ) := by positivity
  unfold contourUpperEnd TiltedIsing.InTopSlab
  push_cast
  simp only [zero_add]
  nlinarith [hratio]

/-- Integrating a closed periodic cochain from the lower end gives a periodic potential with
exactly that disagreement set and zero values on both ends. -/
private theorem closedZeroEndCochain_has_filling
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : Set Bond)
    (hγ : IsClosedZeroEndCochain n Θ₁ Θ₂ M γ) :
    ∃ τ : Cube → Bool,
      IsClosedContourConfig n Θ₁ Θ₂ M τ ∧ disagreementBonds τ = γ := by
  classical
  rcases hγ with ⟨⟨hperiod, havoid, hsquare⟩, hparity⟩
  let g : Cube → Fin 3 → Bool := fun c i => decide ((c, i) ∈ γ)
  let lo := contourLowerEnd Θ₁ Θ₂ M
  let hi := contourUpperEnd M
  let τ : Cube → Bool := fun c =>
    TiltedIsing.Impl.staircaseIntegral g c ^^ TiltedIsing.Impl.staircaseIntegral g lo
  have hstep (c : Cube) (i : Fin 3) :
      τ (c + TiltedIsing.unitVec i) = (τ c ^^ g c i) := by
    dsimp [τ]
    rw [TiltedIsing.Impl.staircaseIntegral_step g hsquare c i]
    cases TiltedIsing.Impl.staircaseIntegral g c <;>
      cases TiltedIsing.Impl.staircaseIntegral g lo <;>
      cases g c i <;> rfl
  have hdis (c : Cube) (i : Fin 3) :
      (τ c ≠ τ (c + TiltedIsing.unitVec i)) ↔ (c, i) ∈ γ := by
    rw [hstep]
    by_cases hm : (c, i) ∈ γ <;> cases ht : τ c <;> simp [g, hm, ht]
  have hlo : τ lo = false := by
    dsimp [τ, lo]
    simp [TiltedIsing.Impl.staircaseIntegral]
  have hbottom : ∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c → τ c = false := by
    intro c hc
    let q := lo ⊓ c
    have hqlo : q ≤ lo := inf_le_left
    have hqc : q ≤ c := inf_le_right
    have hqbot : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M q :=
      TiltedIsing.Impl.inBottomSlab_of_le n Θ₁ Θ₂ M hqlo
        (contourLowerEnd_inBottomSlab n Θ₁ Θ₂ M)
    have hbox : ∀ d, q ≤ d → TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d → τ q = τ d := by
      intro d hqd hd
      apply TiltedIsing.Impl.face_box_eq τ q d hqd
      intro e i he hei
      have hcoord := cube_step_le e i
      have hebot : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M e :=
        TiltedIsing.Impl.inBottomSlab_of_le n Θ₁ Θ₂ M
          (hcoord.trans hei) hd
      have heibot : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M
          (e + TiltedIsing.unitVec i) :=
        TiltedIsing.Impl.inBottomSlab_of_le n Θ₁ Θ₂ M hei hd
      have hnot := havoid.1 e i hebot heibot
      by_contra hneq
      exact hnot ((hdis e i).mp hneq)
    have hqlo' := hbox lo hqlo (contourLowerEnd_inBottomSlab n Θ₁ Θ₂ M)
    have hqc' := hbox c hqc hc
    rw [hlo] at hqlo'
    exact hqc'.symm.trans hqlo'
  have hhi : τ hi = false := by
    let gz : ℤ → Bool := fun z => decide (((0, 0, z), 2) ∈ γ)
    let f : ℤ → Bool := fun z => τ (0, 0, z)
    have hstepZ : ∀ z, Bool.xor (gz z) false = Bool.xor (f z) (f (z + 1)) := by
      intro z
      have hiff : f z ≠ f (z + 1) ↔ ((0, 0, z), 2) ∈ γ := by
        simpa [f, TiltedIsing.unitVec, Prod.mk_add_mk] using hdis (0, 0, z) 2
      have hdec : decide (((0, 0, z), 2) ∈ γ) = decide (f z ≠ f (z + 1)) := by
        by_cases hm : ((0, 0, z), 2) ∈ γ
        · have hne := hiff.mpr hm
          simp [hm, hne]
        · have hne : ¬ f z ≠ f (z + 1) := fun h => hm (hiff.mp h)
          simp [hm, hne]
      have hmark : gz z = Bool.xor (f z) (f (z + 1)) := by
        calc
          gz z = decide (((0, 0, z), 2) ∈ γ) := rfl
          _ = decide (f z ≠ f (z + 1)) := hdec
          _ = Bool.xor (f z) (f (z + 1)) := boolDecide_ne_eq_xor _ _
      rw [hmark]
      simp
    have hrel : ∀ z, TiltedIsing.Impl.lineIntegral gz z = Bool.xor (f 0) (f z) := by
      intro z
      exact lineIntegral_eq_xor_of_step gz f hstepZ z
    change TiltedIsing.Impl.lineIntegral gz (contourLowerEnd Θ₁ Θ₂ M).2.2 =
      TiltedIsing.Impl.lineIntegral gz (contourUpperEnd M).2.2 at hparity
    have hloFalse : f (contourLowerEnd Θ₁ Θ₂ M).2.2 = false := by
      exact hbottom _ (contourLowerEnd_inBottomSlab n Θ₁ Θ₂ M)
    have hloRel := hrel (contourLowerEnd Θ₁ Θ₂ M).2.2
    have hhiRel := hrel (contourUpperEnd M).2.2
    have hfinish : f (contourUpperEnd M).2.2 = false := by
      have heq : Bool.xor (f 0) (f (contourLowerEnd Θ₁ Θ₂ M).2.2) =
          Bool.xor (f 0) (f (contourUpperEnd M).2.2) :=
        hloRel.symm.trans (hparity.trans hhiRel)
      cases h₀ : f 0 <;>
        cases hℓ : f (contourLowerEnd Θ₁ Θ₂ M).2.2 <;>
        cases hᵤ : f (contourUpperEnd M).2.2 <;> simp_all
    change f (contourUpperEnd M).2.2 = false
    exact hfinish
  have htop : ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c → τ c = false := by
    intro c hc
    let q := c ⊔ hi
    have hcq : c ≤ q := le_sup_left
    have hhiq : hi ≤ q := le_sup_right
    have hqtop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M q :=
      TiltedIsing.Impl.inTopSlab_of_le n Θ₁ Θ₂ M hhiq
        (contourUpperEnd_inTopSlab n Θ₁ Θ₂ M)
    have hbox : ∀ d, d ≤ q → TiltedIsing.InTopSlab n Θ₁ Θ₂ M d → τ d = τ q := by
      intro d hdq hd
      apply TiltedIsing.Impl.face_box_eq τ d q hdq
      intro e i he hei
      have hetop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M e :=
        TiltedIsing.Impl.inTopSlab_of_le n Θ₁ Θ₂ M he hd
      have hcoord := cube_step_le e i
      have heitop : TiltedIsing.InTopSlab n Θ₁ Θ₂ M
          (e + TiltedIsing.unitVec i) :=
        TiltedIsing.Impl.inTopSlab_of_le n Θ₁ Θ₂ M
          (he.trans hcoord) hd
      have hnot := havoid.2 e i hetop heitop
      by_contra hneq
      exact hnot ((hdis e i).mp hneq)
    have hcq' := hbox c hcq hc
    have hhiq' := hbox hi hhiq (contourUpperEnd_inTopSlab n Θ₁ Θ₂ M)
    rw [hhi] at hhiq'
    exact hcq'.trans hhiq'.symm
  have hperiodic (v : Cube) (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
      Function.Periodic τ v := by
    intro c
    have heq : τ = fun c => τ (c + v) := by
      apply TiltedIsing.Impl.binary_eq_of_same_disagreements τ (fun c => τ (c + v))
        (by
          intro d i
          rw [show d + TiltedIsing.unitVec i + v = d + v + TiltedIsing.unitVec i by abel]
          exact (hdis d i).trans ((hperiod d i v hv).symm.trans
            (hdis (d + v) i).symm))
        lo
        ?_
      have hvlo : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (lo + v) :=
        TiltedIsing.Impl.inBottomSlab_add_period n Θ₁ Θ₂ M lo v hv
          (contourLowerEnd_inBottomSlab n Θ₁ Θ₂ M)
      exact (hbottom lo (contourLowerEnd_inBottomSlab n Θ₁ Θ₂ M)).trans
        (hbottom (lo + v) hvlo).symm
    exact (congrFun heq c).symm
  refine ⟨τ, ?_, ?_⟩
  · refine ⟨?_, hbottom, htop, ?_⟩
    · intro c
      constructor
      · have hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
            (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) := by
          refine ⟨1, 0, ?_⟩
          ext <;> simp
        rcases c with ⟨x, y, z⟩
        have hp := hperiodic _ hv (x, y, z)
        simpa [TiltedIsing.unitVec, Prod.mk_add_mk, sub_eq_add_neg] using hp
      · have hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
            (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) := by
          refine ⟨0, 1, ?_⟩
          ext <;> simp
        rcases c with ⟨x, y, z⟩
        have hp := hperiodic _ hv (x, y, z)
        simpa [TiltedIsing.unitVec, Prod.mk_add_mk, sub_eq_add_neg] using hp
    · intro c d hc hd
      rw [hbottom c hc, htop d hd]
  · ext b
    rcases b with ⟨c, i⟩
    exact hdis c i

/-- Edge connectedness of a quotient plaquette cochain, expressed on its lifted bond support.
Two consecutive plaquettes either share an edge or are translates of the same quotient
plaquette (§6.6.1 [`sec:ising-bubbles`]). -/
def IsConnectedPlaquetteCochain (n Θ₁ Θ₂ : ℕ+) (γ : Set Bond) : Prop :=
  ∀ b ∈ γ, ∀ b' ∈ γ,
    Relation.ReflTransGen
      (fun a a' => a ∈ γ ∧ a' ∈ γ ∧
        (TiltedIsing.PlaquetteAdj a a' ∨
          (a'.2 = a.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1)))) b b'

/-- The source's cochain description of a contour: it is a nonempty connected closed plaquette
cochain with zero end parity (§6.6.1 [`sec:ising-bubbles`]). -/
theorem isContourSupport_iff_closed_zero_end_cochain
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : Set Bond) :
    IsContourSupport n Θ₁ Θ₂ M γ ↔
      γ.Nonempty ∧ IsConnectedPlaquetteCochain n Θ₁ Θ₂ γ ∧
        IsClosedZeroEndCochain n Θ₁ Θ₂ M γ := by
  classical
  constructor
  · rintro ⟨τ, hτ, hγ, hne, hconn⟩
    refine ⟨hne, ?_, ?_⟩
    · intro b hb b' hb'
      have h := hconn b hb b' hb'
      have h' : Relation.ReflTransGen
        (fun a a' => τ a.1 ≠ τ (a.1 + TiltedIsing.unitVec a.2) ∧
          τ a'.1 ≠ τ (a'.1 + TiltedIsing.unitVec a'.2) ∧
            (TiltedIsing.PlaquetteAdj a a' ∨
              (a'.2 = a.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1)))) b b' := by
        simpa [TiltedIsing.SamePlaquetteComponent, disagreementBonds] using h
      apply Relation.ReflTransGen.mono ?_ b b' h'
      intro a a' hs
      rcases hs with ⟨ha, ha', hadj⟩
      exact ⟨by rw [← hγ]; exact ha, by rw [← hγ]; exact ha', hadj⟩
    · change (IsPeriodInvariantCochain n Θ₁ Θ₂ γ ∧
        IsEndAvoidingCochain n Θ₁ Θ₂ M γ ∧
          (∀ c i j, i ≠ j →
            (((decide ((c, i) ∈ γ) ^^ decide ((c, j) ∈ γ)) ^^
              (decide ((c + TiltedIsing.unitVec j, i) ∈ γ) ^^
                decide ((c + TiltedIsing.unitVec i, j) ∈ γ))) = false))) ∧
        HasZeroEndParity n Θ₁ Θ₂ M γ
      constructor
      · constructor
        · intro c i v hv
          have hp := closedContourConfig_periodic n Θ₁ Θ₂ M τ hτ v hv
          have hp₀ := hp c
          have hp₁ := hp (c + TiltedIsing.unitVec i)
          have hshift : c + v + TiltedIsing.unitVec i =
              (c + TiltedIsing.unitVec i) + v := by abel
          have hmem : (c, i) ∈ disagreementBonds τ ↔
              (c + v, i) ∈ disagreementBonds τ := by
            change τ c ≠ τ (c + TiltedIsing.unitVec i) ↔
              τ (c + v) ≠ τ (c + v + TiltedIsing.unitVec i)
            rw [hshift, hp₀, hp₁]
          rw [← hγ]
          exact hmem.symm
        · constructor
          · constructor
            · intro c i hc hc' hmem
              have hdis := (Set.ext_iff.mp hγ (c, i)).mpr hmem
              simpa [disagreementBonds, hτ.2.1 c hc,
                hτ.2.1 (c + TiltedIsing.unitVec i) hc'] using hdis
            · intro c i hc hc' hmem
              have hdis := (Set.ext_iff.mp hγ (c, i)).mpr hmem
              simpa [disagreementBonds, hτ.2.2.1 c hc,
                hτ.2.2.1 (c + TiltedIsing.unitVec i) hc'] using hdis
          · intro c i j hij
            have hm₀ : decide ((c, i) ∈ γ) =
                (τ c ^^ τ (c + TiltedIsing.unitVec i)) := by
              rw [← hγ]
              simp only [disagreementBonds, Set.mem_setOf_eq]
              exact boolDecide_ne_eq_xor _ _
            have hm₁ : decide ((c, j) ∈ γ) =
                (τ c ^^ τ (c + TiltedIsing.unitVec j)) := by
              rw [← hγ]
              simp only [disagreementBonds, Set.mem_setOf_eq]
              exact boolDecide_ne_eq_xor _ _
            have hm₂ : decide ((c + TiltedIsing.unitVec j, i) ∈ γ) =
                (τ (c + TiltedIsing.unitVec j) ^^
                  τ (c + TiltedIsing.unitVec j + TiltedIsing.unitVec i)) := by
              rw [← hγ]
              simp only [disagreementBonds, Set.mem_setOf_eq]
              exact boolDecide_ne_eq_xor _ _
            have hm₃ : decide ((c + TiltedIsing.unitVec i, j) ∈ γ) =
                (τ (c + TiltedIsing.unitVec i) ^^
                  τ (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j)) := by
              rw [← hγ]
              simp only [disagreementBonds, Set.mem_setOf_eq]
              exact boolDecide_ne_eq_xor _ _
            rw [hm₀, hm₁, hm₂, hm₃,
              show c + TiltedIsing.unitVec j + TiltedIsing.unitVec i =
                c + TiltedIsing.unitVec i + TiltedIsing.unitVec j by abel]
            cases τ c <;> cases τ (c + TiltedIsing.unitVec i) <;>
              cases τ (c + TiltedIsing.unitVec j) <;>
              cases τ (c + TiltedIsing.unitVec i + TiltedIsing.unitVec j) <;> rfl
      · let g : ℤ → Bool := fun z => decide (((0, 0, z), 2) ∈ γ)
        let f : ℤ → Bool := fun z => τ (0, 0, z)
        have hline : ∀ z, Bool.xor (g z) false = Bool.xor (f z) (f (z + 1)) := by
          intro z
          have hiff : f z ≠ f (z + 1) ↔ ((0, 0, z), 2) ∈ γ := by
            rw [← hγ]
            simpa [disagreementBonds, f, TiltedIsing.unitVec, Prod.mk_add_mk]
          have hmark : g z = Bool.xor (f z) (f (z + 1)) := by
            by_cases hm : ((0, 0, z), 2) ∈ γ
            · have hne := hiff.mpr hm
              have hx : (f z ^^ f (z + 1)) = true := by
                cases hf₀ : f z <;> cases hf₁ : f (z + 1) <;> simp_all
              simp [g, hm, hx]
            · have hne : ¬ f z ≠ f (z + 1) := fun h => hm (hiff.mp h)
              have hx : (f z ^^ f (z + 1)) = false := by
                cases hf₀ : f z <;> cases hf₁ : f (z + 1) <;> simp_all
              simp [g, hm, hx]
          rw [hmark]
          simp
        have hrel : ∀ z, TiltedIsing.Impl.lineIntegral g z = Bool.xor (f 0) (f z) := by
          intro z
          exact lineIntegral_eq_xor_of_step g f hline z
        have hlo := hrel (contourLowerEnd Θ₁ Θ₂ M).2.2
        have hhi := hrel (contourUpperEnd M).2.2
        have hloFalse : f (contourLowerEnd Θ₁ Θ₂ M).2.2 = false :=
          hτ.2.1 _ (contourLowerEnd_inBottomSlab n Θ₁ Θ₂ M)
        have hhiFalse : f (contourUpperEnd M).2.2 = false :=
          hτ.2.2.1 _ (contourUpperEnd_inTopSlab n Θ₁ Θ₂ M)
        have hlo' :
            TiltedIsing.Impl.lineIntegral g (contourLowerEnd Θ₁ Θ₂ M).2.2 = f 0 := by
          simpa [hloFalse] using hlo
        have hhi' : TiltedIsing.Impl.lineIntegral g (contourUpperEnd M).2.2 = f 0 := by
          simpa [hhiFalse] using hhi
        change TiltedIsing.Impl.lineIntegral g (contourLowerEnd Θ₁ Θ₂ M).2.2 =
          TiltedIsing.Impl.lineIntegral g (contourUpperEnd M).2.2
        exact hlo'.trans hhi'.symm
  · rintro ⟨hne, hconn, hclosed⟩
    obtain ⟨τ, hτ, hγ⟩ := closedZeroEndCochain_has_filling n Θ₁ Θ₂ M γ hclosed
    refine ⟨τ, hτ, hγ, hne, ?_⟩
    intro b hb b' hb'
    have h := hconn b hb b' hb'
    apply Relation.ReflTransGen.mono ?_ b b' h
    intro a a' hs
    rcases hs with ⟨ha, ha', hadj⟩
    have haDis : a ∈ disagreementBonds τ := by rw [hγ]; exact ha
    have ha'Dis : a' ∈ disagreementBonds τ := by rw [hγ]; exact ha'
    exact ⟨by simpa [disagreementBonds] using haDis,
      by simpa [disagreementBonds] using ha'Dis, hadj⟩

/-- Contours of the finite cylinder, represented by their periodic lifted disagreement supports.
The lift removes choices of fundamental-domain representatives, while `isingEnergy` below gives
the source's quotient cardinality (§6.6.1 [`sec:ising-bubbles`]). -/
abbrev IsingContour (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {γ : Set Bond // IsContourSupport n Θ₁ Θ₂ M γ}

private theorem closedContour_bottomSlab_nonempty (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    ∃ c : Cube, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c := by
  let z : ℤ := -(M : ℤ) - (Θ₁ : ℕ) - (Θ₂ : ℕ) - 2
  refine ⟨(0, 0, z), ?_⟩
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.property
  have ht₁ : 0 < (Θ₁ : ℝ) := by exact_mod_cast Θ₁.property
  have ht₂ : 0 < (Θ₂ : ℝ) := by exact_mod_cast Θ₂.property
  have ht₁N : 1 ≤ (Θ₁ : ℕ) := Nat.succ_le_of_lt (by positivity)
  have ht₂N : 1 ≤ (Θ₂ : ℕ) := Nat.succ_le_of_lt (by positivity)
  have hsum : (2 : ℝ) ≤ (Θ₁ : ℝ) + (Θ₂ : ℝ) := by
    exact_mod_cast (show 2 ≤ (Θ₁ : ℕ) + (Θ₂ : ℕ) by omega)
  have hdiv : ((((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2) / (n : ℝ) ≤
      (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2 := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    apply (div_le_iff₀ hnpos).2
    have hnonneg : 0 ≤ (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2 := by positivity
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hn)]
  simp only [TiltedIsing.InBottomSlab]
  dsimp [z]
  push_cast
  norm_num
  have hnum : ((Θ₁ : ℕ) : ℝ) * (1 / 2) + ((Θ₂ : ℕ) : ℝ) * (1 / 2) =
      (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2 := by ring
  rw [hnum]
  have hstrict : -(M : ℝ) - (Θ₁ : ℝ) - (Θ₂ : ℝ) - 3 / 2 <
      -(M : ℝ) - ((Θ₁ : ℝ) + (Θ₂ : ℝ)) / 2 := by nlinarith [hsum]
  have hweak : -(M : ℝ) - ((Θ₁ : ℝ) + (Θ₂ : ℝ)) / 2 ≤
      -(M : ℝ) - ((((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) / 2) / (n : ℝ) := by
    linarith [hdiv]
  linarith

/-- A contour filling is determined by its disagreement support and its zero value in the lower
end (§6.6.1 [`sec:ising-bubbles`]). -/
theorem contourFilling_unique (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : Set Bond)
    (τ τ' : Cube → Bool)
    (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (hτ' : IsClosedContourConfig n Θ₁ Θ₂ M τ')
    (hγ : disagreementBonds τ = γ) (hγ' : disagreementBonds τ' = γ) :
    τ = τ' := by
  obtain ⟨c₀, hc₀⟩ := closedContour_bottomSlab_nonempty n Θ₁ Θ₂ M
  have hsame : ∀ c i,
      τ c ≠ τ (c + TiltedIsing.unitVec i) ↔
        τ' c ≠ τ' (c + TiltedIsing.unitVec i) := by
    intro c i
    have heq : disagreementBonds τ = disagreementBonds τ' := hγ.trans hγ'.symm
    have hmem := Set.ext_iff.mp heq (c, i)
    simpa [disagreementBonds] using hmem
  have h₀ : τ c₀ = τ' c₀ := by
    rw [hτ.2.1 c₀ hc₀, hτ'.2.1 c₀ hc₀]
  exact TiltedIsing.Impl.binary_eq_of_same_disagreements τ τ' hsame c₀ h₀

/-- The filling of a contour, fixed to be zero on the exterior ends
(§6.6.1 [`sec:ising-bubbles`]). -/
noncomputable def contourFilling (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : Cube → Bool :=
  Classical.choose γ.2

/-- The chosen filling realizes the contour support and has the specified zero ends. -/
theorem contourFilling_spec (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) :
    IsClosedContourConfig n Θ₁ Θ₂ M (contourFilling n Θ₁ Θ₂ M γ) ∧
      disagreementBonds (contourFilling n Θ₁ Θ₂ M γ) = γ.1 ∧
      γ.1.Nonempty ∧
      ∀ b ∈ γ.1, ∀ b' ∈ γ.1,
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂
          (contourFilling n Θ₁ Θ₂ M γ) b b' :=
  Classical.choose_spec γ.2

/-- The flat tilted reference configuration used to turn a zero-on-both-ends contour filling
into an ordinary finite-cylinder Ising configuration (§6.6.1 [`sec:ising-bubbles`]). -/
private noncomputable def contourReferenceLevel (n Θ₁ Θ₂ : ℕ+) (c : Cube) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

private noncomputable def contourReferenceConfig (n Θ₁ Θ₂ : ℕ+) : Cube → Bool :=
  fun c => decide (contourReferenceLevel n Θ₁ Θ₂ c < 0)

private theorem contourReferenceLevel_period₁ (n Θ₁ Θ₂ : ℕ+) (c : Cube) :
    contourReferenceLevel n Θ₁ Θ₂
        (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
      contourReferenceLevel n Θ₁ Θ₂ c := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold contourReferenceLevel
  push_cast
  field_simp
  ring

private theorem contourReferenceLevel_period₂ (n Θ₁ Θ₂ : ℕ+) (c : Cube) :
    contourReferenceLevel n Θ₁ Θ₂
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
      contourReferenceLevel n Θ₁ Θ₂ c := by
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  unfold contourReferenceLevel
  push_cast
  field_simp
  ring

/-- The flat reference configuration has the prescribed tilted periods and end values. -/
private theorem contourReferenceConfig_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    contourReferenceConfig n Θ₁ Θ₂ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  change (∀ c : Cube,
      contourReferenceConfig n Θ₁ Θ₂
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        contourReferenceConfig n Θ₁ Θ₂ c ∧
      contourReferenceConfig n Θ₁ Θ₂
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        contourReferenceConfig n Θ₁ Θ₂ c) ∧
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      contourReferenceConfig n Θ₁ Θ₂ c = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      contourReferenceConfig n Θ₁ Θ₂ c = false)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · simp only [contourReferenceConfig, contourReferenceLevel_period₁]
    · simp only [contourReferenceConfig, contourReferenceLevel_period₂]
  · intro c hc
    change decide (contourReferenceLevel n Θ₁ Θ₂ c < 0) = true
    apply decide_eq_true
    dsimp [TiltedIsing.InBottomSlab] at hc
    unfold contourReferenceLevel
    linarith
  · intro c hc
    change decide (contourReferenceLevel n Θ₁ Θ₂ c < 0) = false
    apply decide_eq_false
    dsimp [TiltedIsing.InTopSlab] at hc
    unfold contourReferenceLevel
    have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith

private noncomputable def contourConfigEncoding (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) :
    {σ : Cube → Bool // σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M} := by
  let τ := contourFilling n Θ₁ Θ₂ M γ
  refine ⟨fun c => τ c ^^ contourReferenceConfig n Θ₁ Θ₂ c, ?_⟩
  rcases (contourFilling_spec n Θ₁ Θ₂ M γ).1 with
    ⟨hperiod, hbottom, htop, _⟩
  rcases contourReferenceConfig_mem n Θ₁ Θ₂ M with
    ⟨rperiod, rbottom, rtop⟩
  have hperiodτ : ∀ c : Cube,
      τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
        τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c := by
    simpa [τ] using hperiod
  have hbottomτ : ∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c → τ c = false := by
    simpa [τ] using hbottom
  have htopτ : ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c → τ c = false := by
    simpa [τ] using htop
  change (∀ c : Cube,
      (τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) ^^
        contourReferenceConfig n Θ₁ Θ₂
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ))) =
        (τ c ^^ contourReferenceConfig n Θ₁ Θ₂ c) ∧
      (τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) ^^
        contourReferenceConfig n Θ₁ Θ₂
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ))) =
        (τ c ^^ contourReferenceConfig n Θ₁ Θ₂ c)) ∧
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      (τ c ^^ contourReferenceConfig n Θ₁ Θ₂ c) = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      (τ c ^^ contourReferenceConfig n Θ₁ Θ₂ c) = false)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · rw [(hperiodτ c).1, (rperiod c).1]
    · rw [(hperiodτ c).2, (rperiod c).2]
  · intro c hc
    rw [hbottomτ c hc, rbottom c hc]
    rfl
  · intro c hc
    rw [htopτ c hc, rtop c hc]
    rfl

/-- There are finitely many contours in each finite tilted cylinder. -/
theorem isingContours_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Finite (IsingContour n Θ₁ Θ₂ M) := by
  classical
  letI : Finite {σ : Cube → Bool // σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M} :=
    Set.finite_coe_iff.mp (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M)
  apply Finite.of_injective (contourConfigEncoding n Θ₁ Θ₂ M)
  intro γ δ hcode
  apply Subtype.ext
  have hconfig :
      (fun c => contourFilling n Θ₁ Θ₂ M γ c ^^ contourReferenceConfig n Θ₁ Θ₂ c) =
        (fun c => contourFilling n Θ₁ Θ₂ M δ c ^^ contourReferenceConfig n Θ₁ Θ₂ c) := by
    simpa [contourConfigEncoding] using congrArg Subtype.val hcode
  have hfill : contourFilling n Θ₁ Θ₂ M γ = contourFilling n Θ₁ Θ₂ M δ := by
    funext c
    have hc := congrFun hconfig c
    cases hρ : contourReferenceConfig n Θ₁ Θ₂ c <;>
      simpa [hρ] using hc
  rw [← (contourFilling_spec n Θ₁ Θ₂ M γ).2.1,
    ← (contourFilling_spec n Θ₁ Θ₂ M δ).2.1, hfill]

/-- The source area of a contour, counted once per period cell
(§6.6.1 [`sec:ising-bubbles`]). -/
noncomputable def contourArea (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : ℕ :=
  TiltedIsing.isingEnergy n (contourFilling n Θ₁ Θ₂ M γ)

/-- Two contours are incompatible exactly when their lifted plaquettes coincide or share a
dual edge (§6.6.1 [`sec:ising-bubbles`]). -/
def translateBond (δ : Cube) (b : Bond) : Bond := (b.1 + δ, b.2)

/-- Equality of plaquettes in the quotient cylinder, expressed by a period translation of their
cover representatives. -/
def SameCylinderPlaquette (n Θ₁ Θ₂ : ℕ+) (b b' : Bond) : Prop :=
  ∃ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ ∧ b = translateBond δ b'

/-- Dual plaquettes share an edge in the quotient cylinder when some periodic lift pair shares
one in the covering lattice. -/
def CylinderPlaquetteAdj (n Θ₁ Θ₂ : ℕ+) (b b' : Bond) : Prop :=
  ∃ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ ∧
    TiltedIsing.PlaquetteAdj b (translateBond δ b')

def contoursIncompatible {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (γ δ : IsingContour n Θ₁ Θ₂ M) : Prop :=
  ∃ b ∈ γ.1, ∃ b' ∈ δ.1,
    SameCylinderPlaquette n Θ₁ Θ₂ b b' ∨ CylinderPlaquetteAdj n Θ₁ Θ₂ b b'

/-- A contour is incompatible with a fixed interface under the same overlap and shared-edge rule
(§6.6.1 [`sec:ising-bubbles`]).  `I` is the interface's lifted plaquette support. -/
def contourIncompatibleWithInterface {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (γ : IsingContour n Θ₁ Θ₂ M) (I : Set Bond) : Prop :=
  ∃ b ∈ γ.1, ∃ b' ∈ I,
    SameCylinderPlaquette n Θ₁ Θ₂ b b' ∨ CylinderPlaquetteAdj n Θ₁ Θ₂ b b'

/-- A finite contour family is compatible when every distinct pair is compatible. -/
def IsCompatibleContourFamily {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) : Prop :=
  ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → ¬ contoursIncompatible γ δ

/-- The Boltzmann activity of a contour (§6.6.1 [`sec:ising-bubbles`]). -/
noncomputable def contourActivity (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ)
    (γ : IsingContour n Θ₁ Θ₂ M) : ℝ :=
  Real.exp (-β * (contourArea n Θ₁ Θ₂ M γ : ℝ))

/-- The partition function of the unrestricted compatible closed-contour gas, including the
empty family (§6.6.1 [`sec:ising-bubbles`]). -/
noncomputable def closedContourPartitionFunction (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) : ℝ :=
  by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact ∑ F : Finset (IsingContour n Θ₁ Θ₂ M),
    if IsCompatibleContourFamily F then
      ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ
    else 0

/-- The unbounded-sum notation for the source's unrestricted gas partition function
(§6.6.1 [`sec:ising-bubbles`]). -/
noncomputable def closedContourPartitionSeries (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) : ℝ := by
  classical
  exact ∑' F : Finset (IsingContour n Θ₁ Θ₂ M),
    if IsCompatibleContourFamily F then
      ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ
    else 0

/-- The partition sum is a genuine finite sum on every finite cylinder
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem closedContourPartitionFunction_eq_series
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) :
    closedContourPartitionFunction n Θ₁ Θ₂ M β =
      closedContourPartitionSeries n Θ₁ Θ₂ M β := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  simp [closedContourPartitionFunction, closedContourPartitionSeries, tsum_fintype]

/-- The complete source contour gas: its contours, unique fillings, incompatibility rule,
activities, and unrestricted partition function (§6.6.1 [`sec:ising-bubbles`]). -/
structure IsingContourGas (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) where
  contours : Set (IsingContour n Θ₁ Θ₂ M)
  contours_finite : contours.Finite
  cochain_characterization : ∀ γ : IsingContour n Θ₁ Θ₂ M,
    IsContourSupport n Θ₁ Θ₂ M γ.1 ↔
      γ.1.Nonempty ∧ IsConnectedPlaquetteCochain n Θ₁ Θ₂ γ.1 ∧
      IsClosedZeroEndCochain n Θ₁ Θ₂ M γ.1
  filling : (γ : IsingContour n Θ₁ Θ₂ M) → Cube → Bool
  filling_spec : ∀ γ, IsClosedContourConfig n Θ₁ Θ₂ M (filling γ) ∧
    disagreementBonds (filling γ) = γ.1
  filling_unique : ∀ γ τ,
    IsClosedContourConfig n Θ₁ Θ₂ M τ → disagreementBonds τ = γ.1 →
      τ = filling γ
  incompatible : IsingContour n Θ₁ Θ₂ M → IsingContour n Θ₁ Θ₂ M → Prop
  incompatible_eq : incompatible = contoursIncompatible
  incompatibleWithInterface : IsingContour n Θ₁ Θ₂ M → Set Bond → Prop
  incompatibleWithInterface_eq : incompatibleWithInterface = contourIncompatibleWithInterface
  activity : IsingContour n Θ₁ Θ₂ M → ℝ
  activity_eq : ∀ γ, activity γ = contourActivity n Θ₁ Θ₂ M β γ
  partitionFunction : ℝ
  partitionFunction_eq : partitionFunction =
    closedContourPartitionFunction n Θ₁ Θ₂ M β
  partitionFunction_eq_series : partitionFunction =
    closedContourPartitionSeries n Θ₁ Θ₂ M β

/-- **Statement (eq. (6.3) [`eq:ising-contour-filling-weight`]).**

Verbatim Lean statement:
`(n Θ₁ Θ₂ : ℕ+) → (M : ℕ) → (β : ℝ) → IsingContourGas n Θ₁ Θ₂ M β`.

Source correspondence, one clause per source item:
- The finite cylinder Λ of eq. (6.3) [`eq:ising-contour-filling-weight`], whose contours §6.6.1 [`sec:ising-bubbles`] uses: the binders `(n Θ₁ Θ₂ : ℕ+)` and `M` specify
  the cylinder; the structure carrier is the lifted finite-cylinder carrier.
- The possible contours are nonempty edge-connected disagreement sets: `contours` is the subtype
  of `IsContourSupport`, and `cochain_characterization` gives its cochain description.
- Configurations vanish outside Λ and have equal end values: `IsClosedContourConfig` is used by
  the support predicate and the `filling_spec` field.
- Each contour has its unique zero-outside filling: `filling`, `filling_spec`, and
  `filling_unique` record existence and uniqueness.
- Two contours are incompatible when they share a plaquette or adjacent plaquettes share an edge:
  `incompatible` and `incompatibleWithInterface` use the shared plaquette/shared edge relation.
- `zβ(γ)=exp(-β|γ|)` (§6.6.1 [`sec:ising-bubbles`]): `activity` is `contourActivity`.
- The compatible-family partition sum includes the empty family: `partitionFunction` and
  `partitionFunction_eq_series` identify the gas partition function with that series.
- Quantifiers: `β` follows the cylinder parameters, as in the definition of `zβ`; there are no
  source hypotheses or scoped constants. -/
noncomputable def isingContourGas (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) :
    IsingContourGas n Θ₁ Θ₂ M β := by
  classical
  refine
    { contours := Set.univ
      contours_finite := by
        letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
        exact Set.finite_univ
      cochain_characterization := fun γ =>
        isContourSupport_iff_closed_zero_end_cochain n Θ₁ Θ₂ M γ.1
      filling := contourFilling n Θ₁ Θ₂ M
      filling_spec := ?_
      filling_unique := ?_
      incompatible := contoursIncompatible
      incompatible_eq := rfl
      incompatibleWithInterface := contourIncompatibleWithInterface
      incompatibleWithInterface_eq := rfl
      activity := contourActivity n Θ₁ Θ₂ M β
      activity_eq := fun _ => rfl
      partitionFunction := closedContourPartitionFunction n Θ₁ Θ₂ M β
      partitionFunction_eq := rfl
      partitionFunction_eq_series := closedContourPartitionFunction_eq_series n Θ₁ Θ₂ M β }
  · intro γ
    exact ⟨(contourFilling_spec n Θ₁ Θ₂ M γ).1,
      (contourFilling_spec n Θ₁ Θ₂ M γ).2.1⟩
  · intro γ τ hτ hγ
    exact contourFilling_unique n Θ₁ Θ₂ M γ.1 τ
      (contourFilling n Θ₁ Θ₂ M γ) hτ (contourFilling_spec n Θ₁ Θ₂ M γ).1
      hγ (contourFilling_spec n Θ₁ Θ₂ M γ).2.1

/-- The contour family in the gas is finite for every finite cylinder. -/
theorem isingContourGas_contours_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (β : ℝ) :
    (isingContourGas n Θ₁ Θ₂ M β).contours.Finite := by
  exact (isingContourGas n Θ₁ Θ₂ M β).contours_finite

end TiltedIsing.Impl.Ising

end
