import Arena.Basic
import Std

/-!
# P002 — planar subcubic graphs of girth at least 7 (specification 1.2.0)

Planarity is encoded by a finite combinatorial map (rotation system). Darts are
oriented edges, `rot` gives one cyclic order at each vertex, and `rot ∘ reverse`
induces face-boundary walks. Each connected component carries an exact partition
of its darts into face orbits and satisfies the connected Euler equation
`|V_C| + |F_C| = |E_C| + 2`. For an isolated vertex the dart set is empty and its
face partition has one face, so the same equation reads `1 + 1 = 0 + 2`.

For finite connected graphs, a rotation system with Euler characteristic 2 is
equivalent to a cellular embedding in the sphere; applying this componentwise is
the standard combinatorial characterization of finite planar graphs. The target
below therefore freezes ordinary finite planar graphs, not a narrower geometric
class. No connectedness assumption is imposed on the whole graph.
-/

namespace Arena.Spec

abbrev Vertex (n : Nat) := Fin n

def Adj (n : Nat) (A : Vertex n → Vertex n → Prop) : Prop :=
  (∀ u v, A u v → A v u) ∧ (∀ u, ¬ A u u)

inductive Reachable (n : Nat) (A : Vertex n → Vertex n → Prop) : Vertex n → Vertex n → Prop
  | refl (u : Vertex n) : Reachable n A u u
  | step {u v w : Vertex n} : Reachable n A u v → A v w → Reachable n A u w

def HasFourDistinctNeighbors (n : Nat) (A : Vertex n → Vertex n → Prop)
    (v : Vertex n) : Prop :=
  ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    A v a ∧ A v b ∧ A v c ∧ A v d

def Subcubic (n : Nat) (A : Vertex n → Vertex n → Prop) : Prop :=
  ∀ v, ¬ HasFourDistinctNeighbors n A v

def NoShortCycles (n : Nat) (A : Vertex n → Vertex n → Prop) : Prop :=
  (∀ a b c, a ≠ b → b ≠ c → c ≠ a →
    ¬ (A a b ∧ A b c ∧ A c a)) ∧
  (∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (A a b ∧ A b c ∧ A c d ∧ A d a)) ∧
  (∀ a b c d e, a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
    ¬ (A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e a)) ∧
  (∀ a b c d e f, a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
    b ≠ c → b ≠ d → b ≠ e → b ≠ f → c ≠ d → c ≠ e → c ≠ f →
    d ≠ e → d ≠ f → e ≠ f →
    ¬ (A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e f ∧ A f a))

abbrev Dart (n : Nat) (A : Vertex n → Vertex n → Prop) :=
  {p : Vertex n × Vertex n // A p.1 p.2}

def tail {n : Nat} {A : Vertex n → Vertex n → Prop} (d : Dart n A) : Vertex n := d.1.1
def head {n : Nat} {A : Vertex n → Vertex n → Prop} (d : Dart n A) : Vertex n := d.1.2

def reverseDart {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, A u v → A v u) (d : Dart n A) : Dart n A :=
  ⟨(head d, tail d), hsym (tail d) (head d) d.2⟩

def iterateMap {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterateMap f k (f x)

def RotationSystem (n : Nat) (A : Vertex n → Vertex n → Prop) : Prop :=
  ∃ rot : Dart n A → Dart n A,
    (∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂) ∧ (∀ d, ∃ e, rot e = d) ∧
    (∀ d, tail (rot d) = tail d) ∧
    (∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e)

def FaceStep {n : Nat} {A : Vertex n → Vertex n → Prop}
    (hsym : ∀ u v, A u v → A v u) (rot : Dart n A → Dart n A) (d : Dart n A) : Dart n A :=
  rot (reverseDart hsym d)

def ComponentDart (n : Nat) (A : Vertex n → Vertex n → Prop) (root : Vertex n) :=
  {d : Dart n A // Reachable n A root (tail d)}

def ComponentVertices (n : Nat) (A : Vertex n → Vertex n → Prop) (root : Vertex n) :=
  {v : Vertex n // Reachable n A root v}

def ComponentEdge (n : Nat) (A : Vertex n → Vertex n → Prop) (root : Vertex n) :=
  {e : Vertex n × Vertex n // e.1.val < e.2.val ∧ A e.1 e.2 ∧ Reachable n A root e.1}

def HasFiniteCard (α : Type) (k : Nat) : Prop :=
  ∃ encode : α → Fin k,
    (∀ x y, encode x = encode y → x = y) ∧
    (∀ i, ∃ x, encode x = i)

def PlaneMap (n : Nat) (A : Vertex n → Vertex n → Prop)
    (hsym : ∀ u v, A u v → A v u) : Prop :=
  ∃ rot : Dart n A → Dart n A,
    (∀ d₁ d₂, rot d₁ = rot d₂ → d₁ = d₂) ∧ (∀ d, ∃ e, rot e = d) ∧
    (∀ d, tail (rot d) = tail d) ∧
    (∀ d e, tail d = tail e → ∃ k, iterateMap rot k d = e) ∧
    ∀ root : Vertex n,
      (∃ v, A root v) →
      ∃ vertexCount edgeCount faceCount : Nat,
        HasFiniteCard (ComponentVertices n A root) vertexCount ∧
        HasFiniteCard (ComponentEdge n A root) edgeCount ∧
        -- Codes enumerate face-step orbits: codes are surjective and equal
        -- exactly for darts in the same orbit; they are not injective on darts.
        (∃ faceCode : ComponentDart n A root → Fin faceCount,
          (∀ i, ∃ d, faceCode d = i) ∧
          (∀ d e, faceCode d = faceCode e ↔
            ∃ k, iterateMap (FaceStep hsym rot) k d.1 = e.1)) ∧
        vertexCount + faceCount = edgeCount + 2

def L21Labeling (n : Nat) (A : Vertex n → Vertex n → Prop) : Prop :=
  ∃ label : Vertex n → Fin 10,
    (∀ u v, A u v →
      (Int.ofNat (label u).val - Int.ofNat (label v).val).natAbs ≥ 2) ∧
    (∀ u w v, A u w → A w v → u ≠ v → label u ≠ label v)

def Target : Prop :=
  ∀ n : Nat, ∀ A : Vertex n → Vertex n → Prop,
    (hAdj : Adj n A) → Subcubic n A → NoShortCycles n A →
    PlaneMap n A hAdj.1 →
    L21Labeling n A

end Arena.Spec
