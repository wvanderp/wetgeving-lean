import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Agentschappen

/-!
# Comptabiliteitswet 2016: jaarverslag, rijksrekening, slotverschillen en decharge (art. 2.29–2.36, 2.40 en 4.17 lid 5)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>

Wanneer de stukken er moeten zijn, staat in `H02/Kalender.lean`.
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## Het jaarverslag (art. 2.29–2.34) -/

/-- Wat een jaarverslag bevat (art. 2.31). -/
@[artikel "2.31"]
inductive Verslagdeel where
  /-- a. -/
  | beleid
  /-- b. -/
  | bedrijfsvoering
  /-- c, met toelichting per artikel. -/
  | verantwoordingsstaat
  /-- d. -/
  | agentschapsstaat
  /-- e, met toelichting. -/
  | saldibalans
  deriving DecidableEq, Repr

/-- Art. 2.31: wat er ten minste in moet. Een staat van agentschappen alleen als het ministerie die heeft. -/
@[artikel "2.31"]
def verplichteVerslagdelen (heeftAgentschap : Bool) : List Verslagdeel :=
  [.beleid, .bedrijfsvoering, .verantwoordingsstaat] ++ (if heeftAgentschap then [.agentschapsstaat] else []) ++ [.saldibalans]

/-- Art. 2.31: is het jaarverslag compleet? -/
@[artikel "2.29" 2, artikel "2.31"]
def jaarverslagCompleet (heeftAgentschap : Bool) (delen : List Verslagdeel) : Bool := (verplichteVerslagdelen heeftAgentschap).all delen.contains

/-- Een ministerie zonder agentschap kan zonder die staat; een saldibalans heeft iedereen nodig. -/
theorem jaarverslag_delen (a : Bool) : jaarverslagCompleet a [.beleid, .bedrijfsvoering, .verantwoordingsstaat, .saldibalans] = !a ∧ jaarverslagCompleet a [.beleid, .bedrijfsvoering, .verantwoordingsstaat, .agentschapsstaat] = false ∧ jaarverslagCompleet a [.beleid, .bedrijfsvoering, .verantwoordingsstaat, .agentschapsstaat, .saldibalans] = true ∧
    jaarverslagCompleet a [.bedrijfsvoering, .verantwoordingsstaat, .agentschapsstaat, .saldibalans] = false ∧ jaarverslagCompleet a [.beleid, .verantwoordingsstaat, .agentschapsstaat, .saldibalans] = false ∧ jaarverslagCompleet a [.beleid, .bedrijfsvoering, .agentschapsstaat, .saldibalans] = false := by cases a <;> decide

/-- Eén regel van de verantwoordingsstaat: het artikel, de soort en de bedragen (art. 2.32 lid 2). -/
@[artikel "2.32" 2]
structure Verantwoordingsregel where
  artikel : Nat
  soort : Artikelsoort
  uitgaven : Raming
  deriving DecidableEq, Repr

/-- Art. 2.32 lid 2 onder c–e: de twee bedragen die naast elkaar staan: het oorspronkelijk vastgestelde en het gerealiseerde. -/
@[artikel "2.32" 2]
def Verantwoordingsregel.naastElkaar (r : Verantwoordingsregel) : Int × Int := (r.uitgaven.vastgesteld, r.uitgaven.gerealiseerd)

/-- Art. 2.32 lid 2 en 3: volgt de staat de volgorde van de begroting, met nihil bij "Nog onverdeeld"? -/
@[artikel "2.32" 2, artikel "2.32" 3]
def verantwoordingsstaatInOrde (begroting : List Begrotingsartikel) (staat : List Verantwoordingsregel) : Bool :=
  staat.map (fun r => (r.artikel, r.soort)) == begroting.map (fun a => (a.nummer, a.soort)) && staat.all fun r => r.soort != .nogOnverdeeld || r.uitgaven.gerealiseerd == 0

/-- **Wat de Kamer in het jaarverslag ziet, is niet het slotverschil.** De staat vergelijkt met de begroting van Prinsjesdag, het slotverschil met de begroting na alle wijzigingen. Het verschil daartussen is precies wat er onderweg is bijgesteld. -/
theorem slotverschil_naastJaarverslag (r : Verantwoordingsregel) : r.naastElkaar.2 - r.naastElkaar.1 = r.uitgaven.slotverschil + r.uitgaven.wijzigingen.sum := by
  simp only [Verantwoordingsregel.naastElkaar, Raming.slotverschil]; omega

/-- Vastgesteld op 100, met 30 verhoogd en 125 uitgegeven: het jaarverslag laat 25 te veel zien, de slotwet 5 te weinig. -/
theorem slotverschil_voorbeeld : let r : Verantwoordingsregel := ⟨1, .gewoon, ⟨100, [20, 10], 125⟩⟩
    r.naastElkaar = (100, 125) ∧ r.uitgaven.slotverschil = -5 ∧ verantwoordingsstaatInOrde [⟨1, "Wegen", 100, 100, 0, .gewoon⟩] [r] = true ∧ verantwoordingsstaatInOrde [⟨2, "Spoor", 100, 100, 0, .gewoon⟩] [r] = false ∧
    verantwoordingsstaatInOrde [⟨9, "Nog onverdeeld", 0, -40, 0, .nogOnverdeeld⟩] [⟨9, .nogOnverdeeld, ⟨-40, [40], 0⟩⟩] = true ∧ verantwoordingsstaatInOrde [⟨9, "Nog onverdeeld", 0, -40, 0, .nogOnverdeeld⟩] [⟨9, .nogOnverdeeld, ⟨-40, [], 3⟩⟩] = false := by decide

/-- De saldi van een saldibalans (art. 2.34 lid 1). -/
@[artikel "2.34" 1]
inductive Saldopost where
  /-- a, ook wat buiten begrotingsverband is geboekt. -/
  | kasmutaties
  /-- b. -/
  | reserves
  /-- c, zonder garanties. -/
  | verplichtingen
  /-- d. -/
  | garanties
  /-- e, met de voorschotten. -/
  | vorderingenEnSchulden
  /-- f. -/
  | departementaleKassen
  deriving DecidableEq, Repr

/-- Art. 2.34 lid 1 en 2: is de saldibalans compleet, en laat de toelichting zien wat er sinds de vorige veranderde? -/
@[artikel "2.34" 1, artikel "2.34" 2]
def saldibalansCompleet (posten : List Saldopost) (mutatiesToegelicht : Bool) : Bool :=
  ([.kasmutaties, .reserves, .verplichtingen, .garanties, .vorderingenEnSchulden, .departementaleKassen] : List Saldopost).all posten.contains && mutatiesToegelicht

/-- **Garanties staan apart van gewone verplichtingen**: wie ze bij elkaar veegt, heeft geen complete saldibalans. -/
theorem saldibalans_garanties (l : List Saldopost) (h : Saldopost.garanties ∉ l) (t : Bool) : saldibalansCompleet l t = false ∧ saldibalansCompleet [.kasmutaties, .reserves, .verplichtingen, .garanties, .vorderingenEnSchulden, .departementaleKassen] t = t := by
  refine ⟨by simp [saldibalansCompleet, h], by cases t <;> decide⟩

/-! ## Het Financieel jaarverslag van het Rijk (art. 2.29 lid 3, 2.35 en 3.8 lid 2) -/

/-- Eén begroting in de rijksrekening: de totalen van uitgaven, in euro (art. 2.35 lid 2). Ontvangsten gaan net zo. -/
@[artikel "2.35" 2]
structure Rekeningregel where
  geraamd : Int
  gerealiseerd : Int
  deriving DecidableEq, Repr

/-- Art. 2.35 lid 2 onder c: het verschil. -/
@[artikel "2.35" 2]
def Rekeningregel.verschil (r : Rekeningregel) : Int := r.gerealiseerd - r.geraamd

/-- Art. 2.35 lid 2 en 3.8 lid 2: de regel die uit een verantwoordingsstaat volgt. -/
@[artikel "2.35" 2, artikel "3.8" 2]
def rekeningVan (staat : List Verantwoordingsregel) : Rekeningregel := ⟨(staat.map (·.naastElkaar.1)).sum, (staat.map (·.naastElkaar.2)).sum⟩

/-- Art. 3.8 lid 2: sluit de rijksrekening aan op de verantwoordingsstaten van de ministers? -/
@[artikel "3.8" 2]
def rijksrekeningSluitAan (rekening : List Rekeningregel) (staten : List (List Verantwoordingsregel)) : Bool := rekening == staten.map rekeningVan

/-- **Het verschil in de rijksrekening is de som van alle slotverschillen plus alle tussentijdse wijzigingen.** Zo is elke euro terug te voeren op een begrotingsartikel. -/
theorem rijksrekening_opgebouwd (staat : List Verantwoordingsregel) : (rekeningVan staat).verschil = (staat.map (·.uitgaven.slotverschil)).sum + (staat.map (·.uitgaven.wijzigingen.sum)).sum := by
  induction staat with
  | nil => rfl
  | cons r l ih =>
    have h := slotverschil_naastJaarverslag r
    simp only [rekeningVan, Rekeningregel.verschil, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Mee- en tegenvallers vallen in het totaal tegen elkaar weg, maar niet in de aansluiting. -/
theorem rijksrekening_aansluiting (s : List (List Verantwoordingsregel)) : rijksrekeningSluitAan (s.map rekeningVan) s = true ∧ (rekeningVan [⟨1, .gewoon, ⟨100, [], 110⟩⟩, ⟨2, .gewoon, ⟨100, [], 90⟩⟩]).verschil = 0 ∧ rijksrekeningSluitAan [⟨200, 201⟩] [[⟨1, .gewoon, ⟨100, [], 110⟩⟩, ⟨2, .gewoon, ⟨100, [], 90⟩⟩]] = false := by
  refine ⟨by simp [rijksrekeningSluitAan], by decide, by decide⟩

/-- De delen van het Financieel jaarverslag van het Rijk (art. 2.35 lid 1). -/
@[artikel "2.35" 1]
inductive Rijksverslagdeel where
  | totaalbeeld | financieelBeheer | rijksrekening | rijkssaldibalans
  deriving DecidableEq, Repr

/-- Art. 2.29 lid 3 en 2.35 lid 1: is het compleet, en opgesteld door de minister van Financiën? -/
@[artikel "2.29" 3, artikel "2.35" 1]
def rijksverslagCompleet (door : Minister) (delen : List Rijksverslagdeel) : Bool := door == .financien && ([.totaalbeeld, .financieelBeheer, .rijksrekening, .rijkssaldibalans] : List Rijksverslagdeel).all delen.contains

/-- Alleen Financiën stelt het op, en geen deel mag ontbreken. -/
theorem rijksverslag_financien (m : Minister) : (rijksverslagCompleet m [.totaalbeeld, .financieelBeheer, .rijksrekening, .rijkssaldibalans] = true ↔ m = .financien) ∧ rijksverslagCompleet m [.totaalbeeld, .financieelBeheer, .rijksrekening] = false ∧ rijksverslagCompleet m [.totaalbeeld, .financieelBeheer, .rijkssaldibalans] = false ∧
    rijksverslagCompleet m [.totaalbeeld, .rijksrekening, .rijkssaldibalans] = false ∧ rijksverslagCompleet m [.financieelBeheer, .rijksrekening, .rijkssaldibalans] = false := by cases m <;> decide

/-- Art. 2.35 lid 4: de rijkssaldibalans telt per saldopost de saldibalansen van alle ministeries op. -/
@[artikel "2.35" 4]
def rijkssaldibalans (balansen : List (Saldopost → Int)) (p : Saldopost) : Int := (balansen.map (· p)).sum

/-- Komt er een ministerie bij, dan verandert elke post met precies het saldo van dat ministerie. -/
theorem rijkssaldibalans_optellen (b : Saldopost → Int) (l : List (Saldopost → Int)) (p : Saldopost) : rijkssaldibalans (b :: l) p = b p + rijkssaldibalans l p ∧ rijkssaldibalans [] p = 0 := by simp [rijkssaldibalans]

/-- Art. 2.35 lid 4 verwijst naar de saldibalansen van "artikel 2.31, eerste lid, onder e": artikel en lid. -/
@[artikel "2.35" 4]
def art2_35_lid4_verwijzing : String × Nat := ("2.31", 1)

/-- Het aantal genummerde leden van de artikelen over het jaarverslag en zijn staat. -/
@[artikel "2.31", artikel "2.32"]
def aantalLeden : List (String × Nat) := [("2.31", 0), ("2.32", 3)]

/-- **De rijkssaldibalans verwijst naar een eerste lid dat niet bestaat.** Art. 2.31 heeft geen leden, art. 2.32 wel; bedoeld is art. 2.31 onder e. -/
@[verkeerdeVerwijzing in "2.35" lid 4, staat "2.31" lid 1 onder "e", bedoeld "2.31" onder "e"]
theorem art2_35_lidBestaatNiet : aantalLeden.lookup art2_35_lid4_verwijzing.1 = some 0 ∧ art2_35_lid4_verwijzing.2 = 1 ∧ aantalLeden.lookup "2.32" = some 3 := by decide

/-! ## Slotwet en decharge (art. 2.30, 2.36, 2.40 en 4.17 lid 5) -/

/-- Art. 2.30 en 2.36: de slotverschillen die de slotwet per begrotingsstaat moet vaststellen: alles wat niet nul is. -/
@[artikel "2.30", artikel "2.36"]
def slotwetArtikelen (staat : List Verantwoordingsregel) : List (Nat × Int) := (staat.filter (·.uitgaven.slotverschil != 0)).map fun r => (r.artikel, r.uitgaven.slotverschil)

/-- **Wie precies uitgeeft wat na de laatste wijziging is geraamd, heeft geen slotverschil om vast te stellen.** -/
theorem slotwet_leeg (staat : List Verantwoordingsregel) (h : ∀ r ∈ staat, r.uitgaven.gerealiseerd = r.uitgaven.vastgesteld + r.uitgaven.wijzigingen.sum) : slotwetArtikelen staat = [] := by
  simp only [slotwetArtikelen, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro r hr
  simp [Raming.slotverschil, h r hr]

/-- De stand van zaken voor de decharge van een minister (art. 2.40). -/
@[artikel "2.40" 1, artikel "2.40" 2, artikel "2.40" 3, artikel "2.40" 4]
structure Decharge where
  /-- Lid 2: de verklaring van goedkeuring van de Rekenkamer is ontvangen (art. 7.14 lid 2). -/
  verklaring : Bool
  /-- Lid 2: de slotwet is aangenomen (art. 2.39). -/
  slotwetAangenomen : Bool
  /-- Lid 2: "in voorkomende gevallen": `none` als er geen indemniteitswet nodig is, anders of zij is aangenomen (art. 7.22 lid 3). -/
  indemniteitswet : Option Bool
  /-- Lid 1: uitspraak van de Tweede en van de Eerste Kamer. -/
  tweedeKamer : Bool
  eersteKamer : Bool
  deriving DecidableEq, Repr

/-- Art. 2.40 lid 2: kan er over decharge worden beslist? -/
@[artikel "2.40" 2]
def Decharge.mogelijk (d : Decharge) : Bool := d.verklaring && d.slotwetAangenomen && d.indemniteitswet.all id

/-- Art. 2.40 lid 1 en 2: is de minister gedechargeerd? Daarvoor zijn beide Kamers nodig. -/
@[artikel "2.40" 1, artikel "2.40" 2]
def Decharge.verleend (d : Decharge) : Bool := d.mogelijk && d.tweedeKamer && d.eersteKamer

/-- Waar het jaarverslag ligt (art. 2.40 lid 3 en 4). -/
@[artikel "2.40" 3, artikel "2.40" 4]
inductive Ligplaats where
  | tweedeKamer | eersteKamer | ministerVanFinancien
  deriving DecidableEq, Repr

/-- Art. 2.40 lid 3 en 4: het jaarverslag gaat pas verder als de Kamer waar het ligt decharge heeft verleend. -/
@[artikel "2.40" 3, artikel "2.40" 4]
def Decharge.jaarverslagLigtBij (d : Decharge) : Ligplaats :=
  if d.mogelijk && d.tweedeKamer then (if d.eersteKamer then .ministerVanFinancien else .eersteKamer) else .tweedeKamer

/-- Art. 4.17 lid 5: na de decharge neemt Financiën de saldi over in de centrale administratie. -/
@[artikel "4.17" 5]
def saldiOvernemen (d : Decharge) : Bool := d.verleend

/-- **Eén Kamer kan de decharge tegenhouden, en de Rekenkamer ook.** Zonder haar verklaring, of met een indemniteitswet die nog niet is aangenomen, blijft het boek open. Het jaarverslag ligt pas weer bij Financiën als beide Kamers ja hebben gezegd. -/
theorem decharge_eisen (d : Decharge) : (d.verleend = true ↔ d.verklaring = true ∧ d.slotwetAangenomen = true ∧ d.indemniteitswet ≠ some false ∧ d.tweedeKamer = true ∧ d.eersteKamer = true) ∧ (d.jaarverslagLigtBij = .ministerVanFinancien ↔ d.verleend = true) ∧ saldiOvernemen d = d.verleend := by
  obtain ⟨a, b, c, t, e⟩ := d
  rcases c with _ | _ | _ <;> cases a <;> cases b <;> cases t <;> cases e <;> decide

/-- De Eerste Kamer komt pas aan de beurt na de Tweede. -/
theorem decharge_volgorde (a b e : Bool) (c : Option Bool) : (Decharge.mk a b c false e).jaarverslagLigtBij = .tweedeKamer ∧ (Decharge.mk true true none true false).jaarverslagLigtBij = .eersteKamer := by
  simp [Decharge.jaarverslagLigtBij, Decharge.mogelijk]

end Wetgeving.Comptabiliteitswet2016
