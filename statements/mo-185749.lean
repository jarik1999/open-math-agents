import Mathlib

/-!
# Clustering in the composition graph of Boolean functions

Count each edge once per label and head, including loops. Use zero for the
proportion when a set has no incident edges.

Source: https://mathoverflow.net/questions/185749
Credit: @jarik1999
-/

open Finset
open scoped BigOperators Classical
noncomputable section
namespace OMA.S_mo_185749

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev Cube (n : ℕ) := Fin n → Bool

/-- Each allowed map is counted once, even if several coordinate sets witness its dependence. -/
def allowed (n k : ℕ) : Finset (Cube n → Cube n) :=
  univ.filter fun h => ∃ u ∈ (univ : Finset (Fin n)).powersetCard k,
    ∀ x y : Cube n, (∀ i ∈ u, x i = y i) → h x = h y

/-- For a fixed label h, select the heads g whose tail h ∘ g lies in S. -/
def fromSet (h : X → X) (S : Finset (X → X)) : Finset (X → X) :=
  univ.filter fun g => h ∘ g ∈ S

/-- Edges whose two endpoints belong to S. A label h and a head g specify one edge. -/
def internal (H S : Finset (X → X)) : ℕ :=
  ∑ h ∈ H, (S ∩ fromSet h S).card

/-- Edges with at least one endpoint in S, counting a loop once. -/
def incident (H S : Finset (X → X)) : ℕ :=
  ∑ h ∈ H, (S ∪ fromSet h S).card

def countClusters (H : Finset (X → X)) (a : ℕ) (b : ℝ) : ℕ :=
  ((univ : Finset (X → X)).powersetCard a |>.filter
    fun S => b ≤ (internal H S : ℝ) / incident H S).card

abbrev Row (X : Type*) (a : ℕ) := Fin a → X

/-- Every two different columns disagree on some row that occurs. -/
def separated {a : ℕ} (d : Row X a →₀ ℕ) : Prop :=
  ∀ i j, (∀ r ∈ d.support, r i = r j) → i = j

/-- Number of internal edges with a given label and these row multiplicities. -/
def inside {a : ℕ} (d : Row X a →₀ ℕ) (h : X → X) : ℕ :=
  (univ.filter fun j : Fin a => ∃ i : Fin a, ∀ r ∈ d.support, h (r j) = r i).card

/-- Number of edges with a given label whose tail is one of the columns. -/
def outgoing {a : ℕ} (d : Row X a →₀ ℕ) (h : X → X) : ℕ :=
  ∑ i : Fin a, ∏ r : Row X a, (univ.filter fun y : X => h y = r i).card ^ d r

def histInternal {a : ℕ} (H : Finset (X → X)) (d : Row X a →₀ ℕ) : ℕ :=
  ∑ h ∈ H, inside d h

def histIncident {a : ℕ} (H : Finset (X → X)) (d : Row X a →₀ ℕ) : ℕ :=
  ∑ h ∈ H, (a + outgoing d h - inside d h)

def good {a : ℕ} (H : Finset (X → X)) (b : ℝ) (d : Row X a →₀ ℕ) : Prop :=
  separated d ∧ b ≤ (histInternal H d : ℝ) / histIncident H d

/-- A finite sum over row multiplicities, with no graph edges or vertex subsets as inputs. -/
def histogramSum (H : Finset (X → X)) (a : ℕ) (b : ℝ) : ℕ :=
  ∑ d ∈ (univ : Finset (Row X a)).finsuppAntidiag (Fintype.card X),
    if good H b d then d.multinomial else 0

theorem main : ∀ (n k a : ℕ) (b : ℝ),
    countClusters (allowed n k) a b = histogramSum (allowed n k) a b / a.factorial := by
  sorry

end OMA.S_mo_185749
