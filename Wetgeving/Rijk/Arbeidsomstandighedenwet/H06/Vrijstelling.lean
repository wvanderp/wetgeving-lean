import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.AdministratiefBeroep
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H05.Bevelen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H05.Toezicht

/-!
# Arbeidsomstandighedenwet, hoofdstuk 6 (art. 30 en 31): vrijstelling, ontheffing en beroep

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open WetEconomischeDelicten (Nummer Bepaling)

/-- Art. 30 lid 1: van welke voorschriften kan worden afgeweken. -/
@[artikel "30" 1]
def art30_lid1 : List Bepaling := bepalingen!"5; 12 t/m 18; 20"

/-- Wie toestemming geeft om af te wijken (art. 30 lid 1 en 2). -/
@[artikel "30" 1, artikel "30" 2]
inductive Afwijkingsbesluit where
  /-- Lid 1: vrijstelling voor een categorie, door Onze Minister. -/
  | vrijstelling
  /-- Lid 2: ontheffing voor één bedrijf, door een aangewezen toezichthouder; `eisGesteld`: over dit voorschrift is al een eis gesteld (art. 27). -/
  | ontheffing (eisGesteld : Bool)
  deriving DecidableEq, Repr

/-- Art. 30 lid 1 en 2: kan van dit artikel worden afgeweken? -/
@[artikel "30" 1, artikel "30" 2]
def Afwijkingsbesluit.mogelijk (b : Afwijkingsbesluit) (artikel : Nummer) (lid : Option Nat := none) : Bool :=
  art30_lid1.any (·.omvat artikel lid none) && match b with | .vrijstelling => true | .ontheffing eis => !eis

/-- **Van de zorgplicht zelf komt niemand af.** Voor veilig werk (art. 3), voorlichting (art. 8), het melden van ongevallen (art. 9) en de veiligheid van voorbijgangers (art. 10) bestaat geen vrijstelling;
voor de RI&E, de bedrijfsarts en de bedrijfshulpverlening wel. -/
theorem afwijken_grenzen (b : Afwijkingsbesluit) (n : Nummer) (h : n ∈ [nr!"3", nr!"4", nr!"6", nr!"8", nr!"9", nr!"10", nr!"11", nr!"19", nr!"28"]) :
    b.mogelijk n = false ∧ ∀ m ∈ [nr!"5", nr!"12", nr!"13", nr!"14", nr!"14a", nr!"15", nr!"15a", nr!"16", nr!"17", nr!"18", nr!"20"], Afwijkingsbesluit.vrijstelling.mogelijk m = true := by
  refine ⟨?_, by decide⟩
  have : ∀ n ∈ [nr!"3", nr!"4", nr!"6", nr!"8", nr!"9", nr!"10", nr!"11", nr!"19", nr!"28"], art30_lid1.any (·.omvat n none none) = false := by decide
  simp [Afwijkingsbesluit.mogelijk, this n h]

/-- Eerst een eis krijgen en dan om ontheffing vragen, helpt niet. -/
theorem ontheffing_naEis (n : Nummer) (l : Option Nat) : (Afwijkingsbesluit.ontheffing true).mogelijk n l = false := by simp [Afwijkingsbesluit.mogelijk]

/-- Waarom een vrijstelling of ontheffing kan worden ingetrokken (art. 30 lid 6). -/
@[artikel "30" 4, artikel "30" 5, artikel "30" 6]
structure Afwijkingsverloop where
  /-- a -/
  redenVervallen : Bool := false
  /-- b: een voorschrift (lid 5) is niet nageleefd. -/
  voorschriftGeschonden : Bool := false
  /-- c: nieuwe feiten waarmee zij niet, of niet zo, zou zijn verleend. -/
  nieuweFeiten : Bool := false
  deriving DecidableEq, Repr

@[artikel "30" 6]
def Afwijkingsverloop.magIntrekken (v : Afwijkingsverloop) : Bool := v.redenVervallen || v.voorschriftGeschonden || v.nieuweFeiten

/-- Een andere mening is geen grond: zonder een van de drie gronden blijft de ontheffing staan. -/
theorem intrekken_grondNodig : ({} : Afwijkingsverloop).magIntrekken = false := rfl

/-! ## Beroep (art. 31) -/

/-- Een beschikking op grond van deze wet (art. 31). -/
@[artikel "31" 1, artikel "31" 2]
inductive Arbobeschikking where
  /-- Een eis, stillegging of ontheffing van een toezichthouder. -/
  | vanToezichthouder (a : Ambtenaar)
  /-- Art. 28a: het recidivebevel. -/
  | recidivebevel
  /-- Art. 28b. -/
  | last
  /-- Art. 34: de boete. -/
  | boete
  deriving DecidableEq, Repr

/-- Art. 31 lid 2: de beschikking wordt namens Onze Minister gegeven. -/
@[artikel "31" 2]
def Arbobeschikking.namensMinister : Arbobeschikking → Bool
  | .vanToezichthouder a => a == .eigen
  | _ => true

/-- Art. 31 lid 1: administratief beroep bij Onze Minister: alleen tegen een beschikking die niet al namens hem is gegeven. -/
@[artikel "31" 1]
def Arbobeschikking.administratiefBeroep (b : Arbobeschikking) : Bool := !b.namensMinister

/-- De weg naar de rechter volgens de Awb. -/
@[artikel "31" 1]
def Arbobeschikking.alsBeroepenBesluit (b : Arbobeschikking) : Awb.BeroepenBesluit :=
  { grondslag := { regeling := "Arbeidsomstandighedenwet" }, administratiefBeroepOpenOfVerzuimd := b.administratiefBeroep }

/-- **Wie een beschikking krijgt, moet eerst langs de minister**: via bezwaar als zij namens hem is gegeven (art. 7:1 Awb), en anders via administratief beroep. Wie dat beroep overslaat, komt niet bij de
rechter (art. 8:5 Awb). -/
theorem eerstNaarMinister (b : Arbobeschikking) : Awb.art7_1_eerstBezwaar { grondslag := { regeling := "Arbeidsomstandighedenwet" } } = true ∧
    b.alsBeroepenBesluit.vatbaar = b.namensMinister := by
  refine ⟨by decide +kernel, ?_⟩
  have h : ∀ x : Bool, ({ grondslag := { regeling := "Arbeidsomstandighedenwet" }, administratiefBeroepOpenOfVerzuimd := x } : Awb.BeroepenBesluit).vatbaar = !x := by decide +kernel
  simp [Arbobeschikking.alsBeroepenBesluit, Arbobeschikking.administratiefBeroep, h]

/-- **Een boete komt altijd van de minister**, wie haar ook uitdeelt, en het hangt alleen bij een gewone beschikking af van de ambtenaar. -/
theorem administratiefBeroep_wanneer (b : Arbobeschikking) : b.administratiefBeroep = true ↔ ∃ x, b = .vanToezichthouder (.ander x) := by
  cases b with
  | vanToezichthouder a => cases a <;> simp [Arbobeschikking.administratiefBeroep, Arbobeschikking.namensMinister]
  | _ => simp [Arbobeschikking.administratiefBeroep, Arbobeschikking.namensMinister]

/-- **Bij een ambtenaar van een andere minister beslist de staat over zichzelf**, dus geldt de korte termijn van zes weken en niet die van zestien (art. 7:24 Awb). -/
theorem beroepstermijn_kort (e : Dag) : (Awb.beslistermijnBeroep e (.zelfdeRechtspersoon false)).weken_ = 6 ∧ (Awb.beslistermijnBeroep e .andereRechtspersoon).weken_ = 16 ∧
    (Arbobeschikking.vanToezichthouder (.ander true)).administratiefBeroep = true := ⟨rfl, rfl, rfl⟩

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Elk van de drie gronden is genoeg om een ontheffing in te trekken. -/
theorem intrekken_elkeGrond (r v f : Bool) : (Afwijkingsverloop.mk r v f).magIntrekken = (r || v || f) := by cases r <;> cases v <;> cases f <;> decide

end Wetgeving.Arbeidsomstandighedenwet
