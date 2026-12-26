import Basis.Kalender
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bijstand

/-!
# Arbeidsomstandighedenwet, art. 20–23 en 25: certificaten en de instellingen die ze geven

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-- Een certificaat, of de aanwijzing van een instelling die certificaten geeft (art. 20 lid 2 en 3). -/
@[artikel "20" 1, artikel "20" 2, artikel "20" 3]
structure Certificaat where
  /-- Lid 3: "voor een beperkte tijdsduur": van en tot en met. -/
  van : Dag
  totEnMet : Dag
  /-- Lid 3: beperking en voorschriften staan in het stuk zelf. -/
  vermeldBeperkingen : Bool
  /-- Lid 2: geschorst of ingetrokken. -/
  geschorstOfIngetrokken : Bool := false
  deriving DecidableEq, Repr

vereist Arbeidsomstandighedenbesluit voor Certificaat omdat "art. 20 lid 1 en 4: voor welk werk, en de gronden om te weigeren of in te trekken"
vereist KaderwetZelfstandigeBestuursorganen voor Certificaat omdat "art. 20 lid 2: de kaderwet geldt niet voor de aangewezen instellingen"

/-- Art. 20 lid 2 en 3: het certificaat geldt op dag `d`. -/
@[artikel "20" 2, artikel "20" 3]
def Certificaat.geldt (c : Certificaat) (d : Dag) : Bool := decide (c.van ≤ d) && decide (d ≤ c.totEnMet) && c.vermeldBeperkingen && !c.geschorstOfIngetrokken

/-- Art. 20 lid 2: wie een certificaat geeft: Onze Minister, of een instelling met een geldende aanwijzing. -/
@[artikel "20" 2]
def magCertificeren (doorMinister : Bool) (aanwijzing : Option Certificaat) (d : Dag) : Bool := doorMinister || aanwijzing.any (·.geldt d)

/-- Art. 14 lid 1 en 20: een deskundige van wie het certificaat door een bevoegde instelling is gegeven en nu geldt. -/
@[artikel "20" 1, artikel "20" 2]
def deskundigeMetCertificaat (c : Certificaat) (doorMinister : Bool) (aanwijzing : Option Certificaat) (afgegeven d : Dag) : Arbodeskundige :=
  ⟨c.geldt d && magCertificeren doorMinister aanwijzing afgegeven, false⟩

/-- **Een verlopen certificaat maakt van een arbodeskundige een gewone adviseur.** Dat geldt ook voor papier van een instelling zonder aanwijzing. -/
theorem certificaat_verlopen (c : Certificaat) (d : Nat) (h : c.totEnMet < d) (m : Bool) (a : Option Certificaat) (g : Dag) :
    (deskundigeMetCertificaat c m a g d).bevoegd = false ∧ (deskundigeMetCertificaat c false none g d).bevoegd = false := by
  have : ¬ d ≤ c.totEnMet := Nat.not_le.2 h
  simp [deskundigeMetCertificaat, Arbodeskundige.bevoegd, Certificaat.geldt, magCertificeren, this]

/-- De kosten rond een certificaat of aanwijzing (art. 20 lid 4–7). -/
@[artikel "20" 4, artikel "20" 5, artikel "20" 6]
structure Certificaatkosten where
  /-- Lid 4 onder d: vergoeding voor de afgifte of aanwijzing, volgens de algemene maatregel van bestuur. -/
  afgifte : Nat
  /-- Lid 5: onderzoek of nog aan de voorwaarden wordt voldaan. -/
  heronderzoek : Nat
  /-- Lid 5: dat onderzoek en die kosten staan in een voorschrift bij het certificaat. -/
  heronderzoekInVoorschrift : Bool
  /-- Lid 6: kosten van ingeschakelde derden. -/
  derden : Nat
  deriving DecidableEq, Repr

/-- Art. 20 lid 4–6: wat ten hoogste ten laste komt van de houder, de instelling of de aanvrager. -/
@[artikel "20" 4, artikel "20" 5, artikel "20" 6]
def Certificaatkosten.voorHouder (k : Certificaatkosten) : Nat := k.afgifte + (if k.heronderzoekInVoorschrift then k.heronderzoek else 0) + k.derden

/-- **Een onaangekondigde controle betaalt de houder niet.** Alleen als het onderzoek en de kosten vooraf in een voorschrift staan, kan de rekening naar hem. -/
theorem heronderzoek_vooraf (a h d : Nat) : (Certificaatkosten.mk a h false d).voorHouder = a + d ∧ (Certificaatkosten.mk a h true d).voorHouder = a + h + d := by
  simp [Certificaatkosten.voorHouder]

/-- Wat Onze Minister met een aangewezen instelling doet (art. 21, 22, 23 en 25). -/
@[artikel "21" 1, artikel "21" 2, artikel "22" 1, artikel "22" 2, artikel "23", artikel "25"]
inductive Instellingstoezicht where
  /-- Art. 21 lid 1: kosteloos inlichtingen; `nodig`: redelijkerwijs nodig voor zijn taak. -/
  | inlichtingen (nodig : Bool)
  /-- Art. 21 lid 2: een periodiek verslag, als een algemene maatregel van bestuur dat eist. -/
  | verslag (geeist : Bool)
  /-- Art. 22: een aanwijzing over de uitoefening van de taak; `individueelGeval`: over één zaak. -/
  | aanwijzing (individueelGeval : Bool)
  /-- Art. 23: een voorziening bij taakverwaarlozing; `naarBehoren`: de instelling doet haar werk goed. -/
  | voorziening (naarBehoren : Bool)
  /-- Art. 25: toezien op een rechtmatige en doeltreffende uitvoering. -/
  | toezien
  deriving DecidableEq, Repr

/-- Art. 21–23 en 25: mag de minister dit, en moet de instelling dus meewerken (art. 22 lid 2)? -/
@[artikel "21" 1, artikel "21" 2, artikel "22" 1, artikel "22" 2, artikel "23", artikel "25"]
def Instellingstoezicht.toegestaan : Instellingstoezicht → Bool
  | .inlichtingen nodig => nodig
  | .verslag geeist => geeist
  | .aanwijzing individueel => !individueel
  | .voorziening naarBehoren => !naarBehoren
  | .toezien => true

/-- **De minister kan de werkwijze voorschrijven, maar niet zeggen wie een certificaat krijgt.** Wil hij dat in één geval zelf bepalen, dan moet hij het zelf afgeven (art. 20 lid 2). -/
theorem minister_nietInZaak : (Instellingstoezicht.aanwijzing true).toegestaan = false ∧ (Instellingstoezicht.aanwijzing false).toegestaan = true ∧
    ∀ d, magCertificeren true none d = true := ⟨rfl, rfl, fun _ => rfl⟩

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een certificaat geldt van de eerste tot en met de laatste dag, als het zijn beperkingen noemt en niet is geschorst. -/
theorem certificaat_elkeEis (v g : Bool) : ([4, 5, 9, 10].map fun d => (Certificaat.mk 5 9 v g).geldt d) = [false, v && !g, v && !g, false] := by cases v <;> cases g <;> decide

/-- Een instelling met een geldende aanwijzing mag certificeren, ook al is zij de minister niet. -/
theorem instelling_certificeert : magCertificeren false (some ⟨5, 9, true, false⟩) 7 = true ∧ magCertificeren false (some ⟨5, 9, true, false⟩) 10 = false ∧ magCertificeren false none 7 = false := by decide

/-- Het toezicht op instellingen kent grenzen: alleen wat nodig, geëist of verzuimd is. -/
theorem instellingstoezicht_grenzen (x : Bool) : [Instellingstoezicht.inlichtingen x, .verslag x, .voorziening x, .toezien].map (·.toegestaan) = [x, x, !x, true] := by cases x <;> decide

end Wetgeving.Arbeidsomstandighedenwet
