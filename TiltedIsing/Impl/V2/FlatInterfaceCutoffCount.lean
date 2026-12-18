-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.FlatConfigs
public import TiltedIsing.Impl.Interface.TranslateCount
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBand
import Mathlib.Tactic

/-! # Flat-wall translate counts -/

@[expose] public section

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Transfer

namespace TiltedIsing.V2

/-- A vertical translate fits the frozen flat walls when its spins obey the flat floor and ceiling
conditions at height `M`. -/
def FlatInterfaceFitsWalls (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool) (M : ℕ) (k : ℤ) : Prop :=
  FlatWalls n Θ₁ Θ₂ M (interfaceVerticalTranslate σ k)

/-- The number of vertical shifts of a spin configuration that fit the flat walls. -/
noncomputable def flatInterfaceTranslateCount (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) (M : ℕ) : ℕ :=
  {k : ℤ | FlatInterfaceFitsWalls n Θ₁ Θ₂ σ M k}.ncard

private theorem flatHeight_coord_decomp (n : ℕ+) (x : ℤ) :
    x = 1 + ((x - 1) / (n : ℤ)) * (n : ℤ) + (x - 1) % (n : ℤ) := by
  have h := Int.mul_ediv_add_emod (x - 1) (n : ℤ)
  nlinarith [h]

private theorem flatHeight_coordinate_remainder (n : ℕ+) (x : ℤ) :
    0 ≤ (x - 1) % (n : ℤ) ∧ (x - 1) % (n : ℤ) < (n : ℤ) := by
  have hn : 0 < (n : ℤ) := by exact_mod_cast n.property
  exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩

/-- On each fundamental torus representative, the centered tilted height differs from the flat
height by a bounded periodic correction. The center offsets in `interfaceTiltedHeight` are
included explicitly. -/
theorem flatHeight_centered_difference (n Θ₁ Θ₂ : ℕ+) (c : Cube) :
    0 ≤ interfaceTiltedHeight n Θ₁ Θ₂ c - flatHeight n Θ₁ Θ₂ c ∧
      interfaceTiltedHeight n Θ₁ Θ₂ c - flatHeight n Θ₁ Θ₂ c ≤
        2 * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) := by
  rcases c with ⟨x,y,z⟩
  have hx := flatHeight_coord_decomp n x
  have hy := flatHeight_coord_decomp n y
  have hxr := flatHeight_coordinate_remainder n x
  have hyr := flatHeight_coordinate_remainder n y
  have hxR : (x : ℝ) = 1 + (((x - 1) / (n : ℤ) : ℤ) : ℝ) * (n : ℕ) +
      (((x - 1) % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hx
  have hyR : (y : ℝ) = 1 + (((y - 1) / (n : ℤ) : ℤ) : ℝ) * (n : ℕ) +
      (((y - 1) % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hy
  have hxrR0 : 0 ≤ (((x - 1) % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hxr.1
  have hxrInt : (x - 1) % (n : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hxrRn : (((x - 1) % (n : ℤ) : ℤ) : ℝ) ≤ (n : ℕ) - 1 := by
    exact_mod_cast hxrInt
  have hyrR0 : 0 ≤ (((y - 1) % (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hyr.1
  have hyrInt : (y - 1) % (n : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hyrRn : (((y - 1) % (n : ℤ) : ℤ) : ℝ) ≤ (n : ℕ) - 1 := by
    exact_mod_cast hyrInt
  have hn : 0 < (n : ℕ) := n.property
  have hnR : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast hn
  have hΘ₁ : 0 ≤ ((Θ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hΘ₂ : 0 ≤ ((Θ₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hΘ₁one : 1 ≤ ((Θ₁ : ℕ) : ℝ) := by exact_mod_cast Θ₁.property
  have hΘ₂one : 1 ≤ ((Θ₂ : ℕ) : ℝ) := by exact_mod_cast Θ₂.property
  have hΘsum : 1 ≤ ((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ) := by linarith
  have hcoord₁ :
      (((x - 1) % (n : ℤ) : ℤ) : ℝ) + 3 / 2 ≤ 3 / 2 * (n : ℕ) := by
    have hnle : 1 ≤ (n : ℕ) := n.property
    have hnleR : 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hnle
    nlinarith
  have hcoord₂ :
      (((y - 1) % (n : ℤ) : ℤ) : ℝ) + 3 / 2 ≤ 3 / 2 * (n : ℕ) := by
    have hnle : 1 ≤ (n : ℕ) := n.property
    have hnleR : 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hnle
    nlinarith
  have hdiff : interfaceTiltedHeight n Θ₁ Θ₂ (x, y, z) -
      flatHeight n Θ₁ Θ₂ (x, y, z) =
      1 / 2 + ((Θ₁ : ℕ) : ℝ) *
        ((((x - 1) % (n : ℤ) : ℤ) : ℝ) + 3 / 2) / (n : ℕ) +
        ((Θ₂ : ℕ) : ℝ) *
        ((((y - 1) % (n : ℤ) : ℤ) : ℝ) + 3 / 2) / (n : ℕ) := by
    simp only [interfaceTiltedHeight, flatHeight]
    push_cast
    rw [hxR, hyR]
    field_simp
    <;> ring_nf
  rw [hdiff]
  constructor
  · positivity
  · have hb₁ :
      ((Θ₁ : ℕ) : ℝ) *
          ((((x - 1) % (n : ℤ) : ℤ) : ℝ) + 3 / 2) / (n : ℕ) ≤
        3 / 2 * ((Θ₁ : ℕ) : ℝ) := by
      rw [div_le_iff₀ hnR]
      nlinarith [mul_le_mul_of_nonneg_left hcoord₁ hΘ₁]
    have hb₂ :
      ((Θ₂ : ℕ) : ℝ) *
          ((((y - 1) % (n : ℤ) : ℤ) : ℝ) + 3 / 2) / (n : ℕ) ≤
        3 / 2 * ((Θ₂ : ℕ) : ℝ) := by
      rw [div_le_iff₀ hnR]
      nlinarith [mul_le_mul_of_nonneg_left hcoord₂ hΘ₂]
    nlinarith

/-- A periodic configuration satisfying the flat walls lies in the frozen enclosing tilted
configuration space. -/
theorem tiltedConfigs_of_flatWalls (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hperiodic : ∀ c,
      σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = σ c ∧
      σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = σ c)
    (hwalls : FlatWalls n Θ₁ Θ₂ M σ) :
    σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) := by
  classical
  let H : ℝ := ((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)
  have hH : 1 ≤ H := by
    dsimp [H]
    have h₁ : 1 ≤ ((Θ₁ : ℕ) : ℝ) := by exact_mod_cast Θ₁.property
    have h₂ : 1 ≤ ((Θ₂ : ℕ) : ℝ) := by exact_mod_cast Θ₂.property
    linarith
  have hEnvelope : (flatEnvelope Θ₁ Θ₂ M : ℝ) = (M : ℝ) + 2 * H + 2 := by
    simp [flatEnvelope, H]
  refine ⟨hperiodic, ?_, ?_⟩
  · intro c hc
    have hheight := (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂
      (flatEnvelope Θ₁ Θ₂ M) c).mp hc
    have hdiff := (flatHeight_centered_difference n Θ₁ Θ₂ c).1
    have hflat : (flatHeight n Θ₁ Θ₂ c : ℝ) < -(M : ℝ) := by
      rw [hEnvelope] at hheight
      linarith
    have hflatInt : flatHeight n Θ₁ Θ₂ c < -(M : ℤ) := by exact_mod_cast hflat
    exact hwalls c |>.1 hflatInt
  · intro c hc
    have hheight := (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂
      (flatEnvelope Θ₁ Θ₂ M) c).mp hc
    have hdiff := (flatHeight_centered_difference n Θ₁ Θ₂ c).2
    have hflat : (M : ℝ) < (flatHeight n Θ₁ Θ₂ c : ℝ) := by
      rw [hEnvelope] at hheight
      linarith
    have hflatInt : (M : ℤ) ≤ flatHeight n Θ₁ Θ₂ c := by exact_mod_cast hflat.le
    exact hwalls c |>.2 hflatInt

/-- A translate belongs to the frozen flat configuration space exactly when it fits the flat
walls. The periodicity premise transports the original spin configuration's physical periods. -/
theorem flatInterfaceFitsWalls_iff_translate_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool)
    (hperiodic : ∀ c,
      σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = σ c ∧
      σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = σ c) (k : ℤ) :
    FlatInterfaceFitsWalls n Θ₁ Θ₂ σ M k ↔
      ∃ τ : {ρ : TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (flatEnvelope Θ₁ Θ₂ M) //
          ρ ∈ flatConfigs n Θ₁ Θ₂ M},
        τ.1.1 = interfaceVerticalTranslate σ k := by
  constructor
  · intro hwalls
    have hperiodic' : ∀ c,
        (interfaceVerticalTranslate σ k)
            (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
            interfaceVerticalTranslate σ k c ∧
          (interfaceVerticalTranslate σ k)
            (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
            interfaceVerticalTranslate σ k c := by
      intro c
      rcases hperiodic (c + (0, 0, -k)) with ⟨h₁, h₂⟩
      let p₁ : Cube := (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))
      let p₂ : Cube := (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))
      constructor
      · dsimp only [interfaceVerticalTranslate]
        have heq :
            ((c.1 + ((n : ℕ) : ℤ), c.2.1,
                c.2.2 - ((Θ₁ : ℕ) : ℤ)) + (0, 0, -k)) =
              c + (0, 0, -k) + p₁ := by
          ext <;> simp [p₁, Prod.add_def] <;> ring
        rw [heq]
        simpa [p₁, Prod.add_def, sub_eq_add_neg] using h₁
      · dsimp only [interfaceVerticalTranslate]
        have heq :
            ((c.1, c.2.1 + ((n : ℕ) : ℤ),
                c.2.2 - ((Θ₂ : ℕ) : ℤ)) + (0, 0, -k)) =
              c + (0, 0, -k) + p₂ := by
          ext <;> simp [p₂, Prod.add_def] <;> ring
        rw [heq]
        simpa [p₂, Prod.add_def, sub_eq_add_neg] using h₂
    have hcarrier := tiltedConfigs_of_flatWalls n Θ₁ Θ₂ M
      (interfaceVerticalTranslate σ k) hperiodic' hwalls
    refine ⟨⟨⟨interfaceVerticalTranslate σ k, hcarrier⟩, ?_⟩, rfl⟩
    change FlatWalls n Θ₁ Θ₂ M (interfaceVerticalTranslate σ k)
    exact hwalls
  · rintro ⟨τ, hτ⟩
    have hw : FlatWalls n Θ₁ Θ₂ M τ.1.1 := by
      have hmem := τ.2
      change FlatWalls n Θ₁ Θ₂ M τ.1.1 at hmem
      exact hmem
    rw [hτ] at hw
    exact hw

/-- The integer wall margin used to compare flat and centered tilted heights. -/
def flatInterfaceTranslateMargin (Θ₁ Θ₂ : ℕ+) : ℕ :=
  2 * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) + 2

theorem flatInterfaceFitsWalls_imp_outerTiltedFit (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (k : ℤ)
    (hfit : FlatInterfaceFitsWalls n Θ₁ Θ₂ σ M k) :
    InterfaceFitsBand n Θ₁ Θ₂ σ (M + flatInterfaceTranslateMargin Θ₁ Θ₂) k := by
  let margin := flatInterfaceTranslateMargin Θ₁ Θ₂
  let τ := interfaceVerticalTranslate σ k
  change FlatWalls n Θ₁ Θ₂ M τ at hfit
  have hmargin : (margin : ℝ) =
      2 * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) + 2 := by
    simp [margin, flatInterfaceTranslateMargin]
  have hmarginLarge :
      2 * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) ≤ (margin : ℝ) := by
    rw [hmargin]
    linarith
  constructor
  · intro c hc
    let d := c + (0, 0, k)
    have hcancel : τ d = σ c := by
      simp [τ, d, interfaceVerticalTranslate, Prod.add_def]
    have hbelow : (flatHeight n Θ₁ Θ₂ d : ℝ) < (M : ℝ) := by
      by_contra hn
      have hfalse := (hfit d).2 (by exact_mod_cast (le_of_not_gt hn))
      rw [hcancel] at hfalse
      simp [hc] at hfalse
    have hheight := (flatHeight_centered_difference n Θ₁ Θ₂ d).2
    have htop : interfaceTiltedHeight n Θ₁ Θ₂ d ≤ (M : ℝ) + (margin : ℝ) := by
      linarith
    have hver : interfaceTiltedHeight n Θ₁ Θ₂ d =
        interfaceTiltedHeight n Θ₁ Θ₂ c + k := by
      simpa [d] using interfaceTiltedHeight_vertical n Θ₁ Θ₂ c k
    rw [hver] at htop
    push_cast
    exact htop
  · intro c hc
    let d := c + (0, 0, k)
    have hcancel : τ d = σ c := by
      simp [τ, d, interfaceVerticalTranslate, Prod.add_def]
    have habove : -(M : ℤ) ≤ flatHeight n Θ₁ Θ₂ d := by
      by_contra hn
      have htrue := (hfit d).1 (lt_of_not_ge hn)
      rw [hcancel] at htrue
      simp [hc] at htrue
    have hheight := (flatHeight_centered_difference n Θ₁ Θ₂ d).1
    have hbottom : -((M : ℝ) + (margin : ℝ)) ≤
        interfaceTiltedHeight n Θ₁ Θ₂ d := by
      have haboveR : -(M : ℝ) ≤ (flatHeight n Θ₁ Θ₂ d : ℝ) := by
        exact_mod_cast habove
      linarith
    have hver : interfaceTiltedHeight n Θ₁ Θ₂ d =
        interfaceTiltedHeight n Θ₁ Θ₂ c + k := by
      simpa [d] using interfaceTiltedHeight_vertical n Θ₁ Θ₂ c k
    rw [hver] at hbottom
    push_cast
    exact hbottom

private theorem innerTiltedFit_imp_flatFit (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (hM : flatInterfaceTranslateMargin Θ₁ Θ₂ ≤ M)
    (σ : Cube → Bool) (k : ℤ)
    (hfit : InterfaceFitsBand n Θ₁ Θ₂ σ
      (M - flatInterfaceTranslateMargin Θ₁ Θ₂) k) :
    FlatInterfaceFitsWalls n Θ₁ Θ₂ σ M k := by
  let margin := flatInterfaceTranslateMargin Θ₁ Θ₂
  let τ := interfaceVerticalTranslate σ k
  have hsub : M - margin + margin = M := Nat.sub_add_cancel hM
  have hsubCast : ((M - margin : ℕ) : ℝ) + (margin : ℝ) = (M : ℝ) := by
    exact_mod_cast hsub
  have hcutoff : ((M - margin : ℕ) : ℝ) = (M : ℝ) - (margin : ℝ) := by
    linarith
  have hmarginPos : 0 < margin := by
    dsimp [margin, flatInterfaceTranslateMargin]
    omega
  have hmarginReal : (margin : ℝ) =
      2 * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) + 2 := by
    simp [margin, flatInterfaceTranslateMargin]
  change FlatWalls n Θ₁ Θ₂ M τ
  intro d
  constructor
  · intro hd
    by_contra hnot
    have hfalse : σ (d + (0, 0, -k)) = false := by
      simpa [τ, interfaceVerticalTranslate, Prod.add_def] using hnot
    have hbottom := hfit.2 (d + (0, 0, -k)) hfalse
    have hver : interfaceTiltedHeight n Θ₁ Θ₂ (d + (0, 0, -k)) + k =
        interfaceTiltedHeight n Θ₁ Θ₂ d := by
      rw [interfaceTiltedHeight_vertical]
      push_cast
      ring_nf
    have hdiff := (flatHeight_centered_difference n Θ₁ Θ₂ d).2
    have hbottom' : -((M - margin : ℕ) : ℝ) ≤ interfaceTiltedHeight n Θ₁ Θ₂ d := by
      rw [← hver]
      simpa only [margin] using hbottom
    have hflatR : (flatHeight n Θ₁ Θ₂ d : ℝ) < -(M : ℝ) := by
      exact_mod_cast hd
    rw [hcutoff] at hbottom'
    rw [hmarginReal] at hbottom'
    linarith
  · intro hd
    by_contra hnot
    have htrue : σ (d + (0, 0, -k)) = true := by
      simpa [τ, interfaceVerticalTranslate, Prod.add_def] using hnot
    have htop := hfit.1 (d + (0, 0, -k)) htrue
    have hver : interfaceTiltedHeight n Θ₁ Θ₂ (d + (0, 0, -k)) + k =
        interfaceTiltedHeight n Θ₁ Θ₂ d := by
      rw [interfaceTiltedHeight_vertical]
      push_cast
      ring_nf
    rw [hver] at htop
    have hflatR : (M : ℝ) ≤ (flatHeight n Θ₁ Θ₂ d : ℝ) := by exact_mod_cast hd
    have hdiff := (flatHeight_centered_difference n Θ₁ Θ₂ d).1
    have hMminusNat : M - margin < M := by omega
    have hMminus : ((M - margin : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hMminusNat
    change interfaceTiltedHeight n Θ₁ Θ₂ d ≤ ((M - margin : ℕ) : ℝ) at htop
    rw [hcutoff] at htop
    have hmarginR : 0 ≤ (margin : ℝ) := by positivity
    linarith

/-- The flat translate count is sandwiched between the two nearby tilted-band counts. -/
theorem flatInterfaceTranslateCount_bound (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N σ) (M : ℕ)
    (hM : flatInterfaceTranslateMargin Θ₁ Θ₂ ≤ M) :
    |(flatInterfaceTranslateCount n Θ₁ Θ₂ σ M : ℝ) - 2 * M| ≤
      2 * (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
        (TiltedIsing.isingEnergy n σ : ℝ) + 2 +
          2 * (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ) := by
  classical
  let margin := flatInterfaceTranslateMargin Θ₁ Θ₂
  let flatShifts := {k : ℤ | FlatInterfaceFitsWalls n Θ₁ Θ₂ σ M k}
  let outerShifts := {k : ℤ | InterfaceFitsBand n Θ₁ Θ₂ σ (M + margin) k}
  let innerShifts :=
    {k : ℤ | InterfaceFitsBand n Θ₁ Θ₂ σ (M - margin) k}
  have hinner : innerShifts ⊆ flatShifts := by
    intro k hk
    exact innerTiltedFit_imp_flatFit n Θ₁ Θ₂ M hM σ k hk
  have houter : flatShifts ⊆ outerShifts := by
    intro k hk
    exact flatInterfaceFitsWalls_imp_outerTiltedFit n Θ₁ Θ₂ M σ k hk
  obtain ⟨d, hd, hd'⟩ := exists_vertical_crossing n Θ₁ Θ₂ N σ hσ
  have houterFinite : outerShifts.Finite := by
    apply (Finset.finite_toSet _).subset
    exact interfaceBandShifts_subset_interval n Θ₁ Θ₂ σ (M + margin) d hd hd'
  have hflatFinite : flatShifts.Finite := houterFinite.subset houter
  have hinnerCard := Set.ncard_le_ncard hinner hflatFinite
  have houterCard := Set.ncard_le_ncard houter houterFinite
  have hinnerReal :
      (interfaceBandTranslateCount n Θ₁ Θ₂ σ (M - margin) : ℝ) ≤
        (flatInterfaceTranslateCount n Θ₁ Θ₂ σ M : ℝ) := by
    exact_mod_cast hinnerCard
  have houterReal :
      (flatInterfaceTranslateCount n Θ₁ Θ₂ σ M : ℝ) ≤
        (interfaceBandTranslateCount n Θ₁ Θ₂ σ (M + margin) : ℝ) := by
    exact_mod_cast houterCard
  have hlow := interfaceBandTranslateCount_bound n Θ₁ Θ₂ N σ hσ hNB (M - margin)
  have hhigh := interfaceBandTranslateCount_bound n Θ₁ Θ₂ N σ hσ hNB (M + margin)
  have hmarginCast : ((M - margin : ℕ) : ℝ) + (margin : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hM
  have hplusCast : ((M + margin : ℕ) : ℝ) = (M : ℝ) + (margin : ℝ) := by
    norm_num
  have hmarginEq : (margin : ℝ) =
      (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ) := by rfl
  have hlowAbs := abs_le.mp hlow
  have hhighAbs := abs_le.mp hhigh
  rw [abs_le]
  constructor
  · have hlowShift : 2 * (M : ℝ) - 2 * (margin : ℝ) =
        2 * ((M - margin : ℕ) : ℝ) := by rw [← hmarginCast]; ring
    calc
      -(2 * (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
          (TiltedIsing.isingEnergy n σ : ℝ) + 2 +
            2 * (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ)) =
          -(2 * (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
            (TiltedIsing.isingEnergy n σ : ℝ) + 2) - 2 * (margin : ℝ) := by
        rw [hmarginEq]
        ring
      _ ≤ ((interfaceBandTranslateCount n Θ₁ Θ₂ σ (M - margin) : ℝ) -
          2 * ((M - margin : ℕ) : ℝ)) - 2 * (margin : ℝ) := by
        linarith [hlowAbs.1]
      _ = (interfaceBandTranslateCount n Θ₁ Θ₂ σ (M - margin) : ℝ) -
          2 * (M : ℝ) := by
        linarith [hlowShift]
      _ ≤ (flatInterfaceTranslateCount n Θ₁ Θ₂ σ M : ℝ) - 2 * (M : ℝ) :=
        sub_le_sub_right hinnerReal _
  · have hhighShift : 2 * (M : ℝ) + 2 * (margin : ℝ) =
        2 * ((M + margin : ℕ) : ℝ) := by rw [hplusCast]; ring
    calc
      (flatInterfaceTranslateCount n Θ₁ Θ₂ σ M : ℝ) - 2 * (M : ℝ) ≤
          (interfaceBandTranslateCount n Θ₁ Θ₂ σ (M + margin) : ℝ) - 2 * (M : ℝ) :=
        sub_le_sub_right houterReal _
      _ = ((interfaceBandTranslateCount n Θ₁ Θ₂ σ (M + margin) : ℝ) -
          2 * ((M + margin : ℕ) : ℝ)) + 2 * (margin : ℝ) := by
        linarith [hhighShift]
      _ ≤ 2 * (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
          (TiltedIsing.isingEnergy n σ : ℝ) + 2 + 2 * (margin : ℝ) := by
        linarith [hhighAbs.2]
      _ = 2 * (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
          (TiltedIsing.isingEnergy n σ : ℝ) + 2 +
            2 * (flatInterfaceTranslateMargin Θ₁ Θ₂ : ℝ) := by
        rw [hmarginEq]

end TiltedIsing.V2

end
