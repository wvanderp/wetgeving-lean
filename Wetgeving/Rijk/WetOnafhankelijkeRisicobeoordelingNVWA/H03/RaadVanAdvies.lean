import Basis.Kalender
import Wetgeving.Rijk.WetOnafhankelijkeRisicobeoordelingNVWA.H02.Openbaarmaking

/-!
# Wet onafhankelijke risicobeoordeling NVWA, art. 6 tot en met 9: de Raad van advies

Bron: BWBR0019795, toestand 2021-07-01.
<https://wetten.overheid.nl/BWBR0019795/2021-07-01>
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

/-! ## Taak (art. 6) -/

/-- De twee taken van de Raad (art. 6 lid 1). -/
@[artikel "6" 1]
inductive Raadstaak where
  /-- Onder a: toezien op onafhankelijke totstandkoming. -/
  | onafhankelijkheid
  /-- Onder b: de wetenschappelijke kwaliteit bewaken. -/
  | kwaliteit
  deriving DecidableEq, Repr

/-- Art. 6 lid 1: over welke stukken de taak gaat. Onder a: "risicobeoordelingen, onderzoeken en daarmee verbonden adviezen"; onder b alleen
"risicobeoordelingen". -/
@[artikel "6" 1]
def art6_lid1_gaatOver : Raadstaak → Stuk → Bool
  | .onafhankelijkheid, _ => true
  | .kwaliteit, s => s == .risicobeoordeling

/-- **De Raad bewaakt de kwaliteit van de beoordeling, niet die van het onderzoek of het advies.** Daar let hij alleen op de onafhankelijkheid. -/
theorem art6_lid1_kwaliteitSmaller (s : Stuk) :
    art6_lid1_gaatOver .onafhankelijkheid s = true ∧ (art6_lid1_gaatOver .kwaliteit s = true ↔ s = .risicobeoordeling) := by
  cases s <;> decide

/-- Art. 6 lid 2: de inspecteur-generaal en de directeur geven "desgevraagd alle gegevens en inlichtingen" die de Raad nodig heeft. -/
@[artikel "6" 2]
def art6_lid2_voldaan (gevraagd nodigVoorTaak verstrekt : Bool) : Bool := !(gevraagd && nodigVoorTaak) || verstrekt

/-- Weigeren mag alleen als de Raad er niet om vroeg, of het niet nodig heeft. -/
theorem art6_lid2_weigeren (g n : Bool) : art6_lid2_voldaan g n false = true ↔ g = false ∨ n = false := by
  cases g <;> cases n <;> decide

/-! ## Samenstelling en benoeming (art. 7) -/

/-- Een lid van de Raad (art. 7 lid 1). -/
@[artikel "7" 1]
structure Raadslid where
  voorzitter : Bool := false
  /-- Benoemd uit de kringen van de wetenschap; anders is het lid een van de twee deskundigen. -/
  wetenschap : Bool
  deskundigVoeding : Bool := false
  deskundigAndereProducten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7 lid 1: vijf leden: drie uit de wetenschap, onder wie de voorzitter, en twee deskundigen. Lezing: de twee dekken samen beide terreinen;
zie de README. -/
@[artikel "7" 1]
def art7_lid1_samenstelling (raad : List Raadslid) : Bool :=
  let deskundigen := raad.filter (!·.wetenschap)
  (raad.filter (·.wetenschap)).length == 3 && deskundigen.length == 2 &&
    ((raad.filter (·.voorzitter)).length == 1 && raad.all fun l => !l.voorzitter || l.wetenschap) &&
    deskundigen.all (fun l => l.deskundigVoeding || l.deskundigAndereProducten) &&
    deskundigen.any (·.deskundigVoeding) && deskundigen.any (·.deskundigAndereProducten)

/-- Een Raad met een deskundige per terrein klopt. Met een voorzitter die geen wetenschapper is, of met twee voedseldeskundigen, klopt hij niet. -/
theorem art7_lid1_gevallen :
    let w : Raadslid := { wetenschap := true }
    let v : Raadslid := { wetenschap := false, deskundigVoeding := true }
    let p : Raadslid := { wetenschap := false, deskundigAndereProducten := true }
    art7_lid1_samenstelling [{ w with voorzitter := true }, w, w, v, p] = true ∧
      art7_lid1_samenstelling [w, w, w, { v with voorzitter := true }, p] = false ∧
      art7_lid1_samenstelling [{ w with voorzitter := true }, w, w, v, v] = false ∧
      art7_lid1_samenstelling [{ w with voorzitter := true }, w, v, p] = false := by decide

/-- Een benoeming (art. 7 lid 2 en 3). -/
@[artikel "7" 2, artikel "7" 3]
structure Benoeming where
  doorOnzeMinister : Bool
  /-- "in overeenstemming met Onze Minister van Volksgezondheid, Welzijn en Sport" -/
  overeenstemmingVWS : Bool
  jaren : Nat
  deriving DecidableEq, Repr

/-- Art. 7 lid 2 en 3: de opeenvolgende benoemingen van één lid zijn geldig: elk van beide ministers, elk ten hoogste vier jaar, en na de eerste nog
eenmaal. -/
@[artikel "7" 2, artikel "7" 3]
def art7_benoemingen (bs : List Benoeming) : Bool :=
  decide (bs.length ≤ 2) && bs.all fun b => b.doorOnzeMinister && b.overeenstemmingVWS && decide (b.jaren ≤ 4)

/-- **Niemand zit langer dan acht jaar in de Raad.** -/
theorem art7_lid3_hoogstensAchtJaar (bs : List Benoeming) (h : art7_benoemingen bs = true) : (bs.map (·.jaren)).sum ≤ 8 := by
  match bs, h with
  | [], _ => simp
  | [a], h => simp [art7_benoemingen] at h ⊢; omega
  | [a, b], h => simp [art7_benoemingen] at h ⊢; omega
  | _ :: _ :: _ :: _, h => simp [art7_benoemingen] at h

/-- Acht jaar kan, een derde benoeming niet, en zonder de minister van VWS gaat het niet. -/
theorem art7_grenzen : art7_benoemingen [⟨true, true, 4⟩, ⟨true, true, 4⟩] = true ∧ art7_benoemingen [⟨true, true, 5⟩] = false ∧
    art7_benoemingen [⟨true, true, 1⟩, ⟨true, true, 1⟩, ⟨true, true, 1⟩] = false ∧ art7_benoemingen [⟨true, false, 4⟩] = false := by decide

/-! ## Nevenfuncties (art. 8) -/

/-- Een nevenfunctie van een lid (art. 8). De drie bezwaren van lid 1 zijn oordelen. -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3]
structure Nevenfunctie where
  /-- Ongewenst "met het oog op een goede vervulling van hun functie". -/
  schaadtFunctievervulling : Bool := false
  /-- Ongewenst voor "de handhaving van hun onafhankelijkheid". -/
  schaadtOnafhankelijkheid : Bool := false
  /-- Ongewenst voor "het vertrouwen in een goede en onafhankelijke functievervulling". -/
  schaadtVertrouwen : Bool := false
  aanvaard : Dag
  /-- Lid 2: de dag waarop het lid zijn voornemen aan de minister meldde. -/
  gemeld : Option Dag := none
  /-- Lid 3: de opgave ligt ter inzage bij de minister. -/
  terInzage : Bool := false
  /-- Lid 3: en staat in de Staatscourant. -/
  inStaatscourant : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8 lid 1: de functie mag. -/
@[artikel "8" 1]
def Nevenfunctie.toegestaan (n : Nevenfunctie) : Bool :=
  !n.schaadtFunctievervulling && !n.schaadtOnafhankelijkheid && !n.schaadtVertrouwen

/-- Art. 8 lid 2: het voornemen is gemeld, dus niet pas na de aanvaarding. -/
@[artikel "8" 2]
def Nevenfunctie.voornemenGemeld (n : Nevenfunctie) : Bool := n.gemeld.any fun d => decide (d ≤ n.aanvaard)

/-- Art. 8 lid 3: de functie is op beide manieren openbaar gemaakt. -/
@[artikel "8" 3]
def Nevenfunctie.openbaar (n : Nevenfunctie) : Bool := n.terInzage && n.inStaatscourant

/-- **Schijn is genoeg.** Elk van de drie bezwaren maakt de functie ontoelaatbaar, ook als alleen het vertrouwen lijdt. -/
theorem Nevenfunctie.elkBezwaar (n : Nevenfunctie) : n.toegestaan = true ↔
    n.schaadtFunctievervulling = false ∧ n.schaadtOnafhankelijkheid = false ∧ n.schaadtVertrouwen = false := by
  simp [toegestaan, and_assoc]

/-- Ook een onschuldige functie moet vooraf worden gemeld, en alleen ter inzage leggen volstaat niet. -/
theorem Nevenfunctie.eisen (d : Dag) :
    ({ aanvaard := d, gemeld := some (d + 1) } : Nevenfunctie).voornemenGemeld = false ∧
      ({ aanvaard := d, gemeld := some d } : Nevenfunctie).voornemenGemeld = true ∧
      ({ aanvaard := d, terInzage := true } : Nevenfunctie).openbaar = false := by
  simp [voornemenGemeld, openbaar]

/-! ## Schorsing en ontslag (art. 7 lid 4) -/

@[artikel "7" 4]
inductive Maatregel where
  | schorsing | ontslag
  deriving DecidableEq, Repr

/-- De reden voor schorsing of ontslag (art. 7 lid 4). -/
@[artikel "7" 4]
inductive Reden where
  | ongeschiktOfOnbekwaam
  /-- "het niet naleven van artikel 8, eerste lid" -/
  | nevenfunctie (n : Nevenfunctie)
  /-- "andere zwaarwegende redenen dan die gelegen zijn in de persoon van de betrokkene of verband houden daarmee" -/
  | andereZwaarwegende (inDePersoon : Bool)
  | eigenVerzoek
  deriving DecidableEq, Repr

/-- Art. 7 lid 4: de reden draagt de maatregel. Op eigen verzoek is alleen ontslag mogelijk. -/
@[artikel "7" 4]
def art7_lid4_kan (m : Maatregel) : Reden → Bool
  | .ongeschiktOfOnbekwaam => true
  | .nevenfunctie n => !n.toegestaan
  | .andereZwaarwegende inDePersoon => !inDePersoon
  | .eigenVerzoek => m == .ontslag

/-- **De minister kan een lastig lid niet om zijn persoon wegsturen.** Schorsen op eigen verzoek kent de wet niet. -/
theorem art7_lid4_bescherming (m : Maatregel) :
    art7_lid4_kan m (.andereZwaarwegende true) = false ∧ (art7_lid4_kan m .eigenVerzoek = true ↔ m = .ontslag) := by
  cases m <;> decide

/-- **Een verzwegen nevenfunctie is op zichzelf geen genoemde ontslaggrond.** Art. 7 lid 4 noemt alleen art. 8 lid 1. Wie een onschuldige functie
niet meldt, overtreedt lid 2, maar kan daarvoor niet op die grond worden ontslagen. -/
theorem art7_lid4_verzwegen (m : Maatregel) (n : Nevenfunctie) (h : n.toegestaan = true) (hg : n.gemeld = none) :
    n.voornemenGemeld = false ∧ art7_lid4_kan m (.nevenfunctie n) = false := by
  simp [Nevenfunctie.voornemenGemeld, hg, art7_lid4_kan, h]

/-! ## Jaarlijkse rapportage (art. 9) -/

/-- Wie de rapportage krijgt (art. 9). -/
@[artikel "9" 1, artikel "9" 2]
inductive Ontvanger where
  | onzeMinister | ministerVWS | inspecteurGeneraal | eersteKamer | tweedeKamer
  deriving DecidableEq, Repr

/-- Art. 9: van wie de ontvanger de rapportage krijgt: van de Raad zelf (lid 1), of via Onze Minister (lid 2). -/
@[artikel "9" 1, artikel "9" 2]
def art9_rechtstreeksVanRaad : Ontvanger → Bool
  | .onzeMinister | .ministerVWS | .inspecteurGeneraal => true
  | .eersteKamer | .tweedeKamer => false

/-- **De Raad schrijft niet zelf aan het parlement:** de Kamers krijgen de rapportage via de minister, en voor het doorsturen noemt lid 2 geen termijn. -/
theorem art9_kamersViaMinister (o : Ontvanger) : art9_rechtstreeksVanRaad o = false ↔ o = .eersteKamer ∨ o = .tweedeKamer := by
  cases o <;> decide

/-- Art. 9 lid 1: "jaarlijks voor 1 juni [...] over het afgelopen kalenderjaar". `jaar` is het jaar waarover de rapportage gaat. -/
@[artikel "9" 1]
def art9_lid1_opTijd (jaar : Nat) (verzonden : Datum) : Bool :=
  decide (Datum.nr ⟨jaar + 1, 1, 1⟩ ≤ verzonden.nr) && decide (verzonden.nr < Datum.nr ⟨jaar + 1, 6, 1⟩)

/-- 31 mei is de laatste dag; het jaar moet voorbij zijn. -/
theorem art9_lid1_grenzen : art9_lid1_opTijd 2025 ⟨2026, 5, 31⟩ = true ∧ art9_lid1_opTijd 2025 ⟨2026, 6, 1⟩ = false ∧
    art9_lid1_opTijd 2025 ⟨2026, 1, 1⟩ = true ∧ art9_lid1_opTijd 2025 ⟨2025, 12, 31⟩ = false := by decide +kernel

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
