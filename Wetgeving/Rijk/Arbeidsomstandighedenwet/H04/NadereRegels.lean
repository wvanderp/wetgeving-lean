import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bijstand

/-!
# Arbeidsomstandighedenwet, art. 16–19: nadere regels, maatwerk, onderzoek en samenwerking

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

De nadere regels zelf staan in het Arbeidsomstandighedenbesluit. Hier staat wat de wet daarvoor toelaat.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-! ## Nadere regels (art. 16) -/

/-- Een verbod dat een algemene maatregel van bestuur kan bevatten (art. 16 lid 3). -/
@[artikel "16" 1, artikel "16" 2, artikel "16" 3]
inductive Verbod where
  /-- a: gevaarlijke arbeid, altijd verboden. -/
  | arbeid
  /-- b: arbeid zolang niet aan de voorwaarden is voldaan. -/
  | arbeidOnderVoorwaarden
  /-- c: een gevaarlijke stof of een gevaarlijk voorwerp in huis hebben. -/
  | stof
  /-- d: zo'n stof zolang niet aan de voorwaarden is voldaan. -/
  | stofOnderVoorwaarden
  /-- e: arbeid zonder gezondheidsonderzoek vooraf. -/
  | arbeidZonderOnderzoek
  deriving DecidableEq, Repr

vereist Arbeidsomstandighedenbesluit voor Verbod omdat "art. 16 lid 1: de nadere regels"

/-- Hoe het er in het bedrijf voor staat. -/
@[artikel "16" 3, artikel "16" 5]
structure Werksituatie where
  /-- Aan de voorwaarden en voorschriften bij het verbod is voldaan. -/
  aanVoorwaarden : Bool
  /-- De werknemer is onderzocht. -/
  onderzocht : Bool
  /-- Lid 5: de uitslag laat het werk toe. -/
  uitslagGoed : Bool := true
  /-- Lid 5: het werk brengt bijzondere gevaren mee voor hemzelf of anderen, of er is een andere bijzondere reden. Alleen dan mag de uitslag tellen. -/
  bijzonderGevaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 16 lid 3 en 5: mag het werk of het bezit ondanks het verbod? -/
@[artikel "16" 3, artikel "16" 5]
def Verbod.toegestaan (s : Werksituatie) : Verbod → Bool
  | .arbeid | .stof => false
  | .arbeidOnderVoorwaarden | .stofOnderVoorwaarden => s.aanVoorwaarden
  | .arbeidZonderOnderzoek => s.onderzocht && (!s.bijzonderGevaar || s.uitslagGoed)

/-- **Een slechte uitslag kost iemand zijn werk alleen als het werk bijzonder gevaarlijk is.** Anders is het onderzoek verplicht, maar beslist de uitslag niets. -/
theorem uitslag_alleenBijGevaar (g : Bool) : Verbod.arbeidZonderOnderzoek.toegestaan ⟨true, true, false, g⟩ = !g ∧
    Verbod.arbeidZonderOnderzoek.toegestaan ⟨true, false, true, g⟩ = false := by cases g <;> decide

/-- Voor wie een voorschrift uit een algemene maatregel van bestuur kan gelden (art. 16 lid 7–10). -/
@[artikel "16" 7, artikel "16" 8, artikel "16" 9, artikel "16" 10]
inductive Normadressaat where
  | werkgever
  | werknemer
  /-- Lid 7 onder a. -/
  | zelfstandige
  /-- Lid 7 onder b. -/
  | werkgeverDieZelfWerkt
  /-- Lid 7 onder c. -/
  | wieVrijwilligersInzet
  /-- Lid 7 onder d. -/
  | vrijwilliger
  /-- Lid 8: eigenaar, beheerder, ontwerper of maker van werkplek of arbeidsmiddel. -/
  | eigenaarOfBeheerder
  /-- Lid 9: een ander. -/
  | ander
  deriving DecidableEq, Repr

/-- Een voorschrift uit de algemene maatregel van bestuur. -/
@[artikel "16" 7, artikel "16" 8, artikel "16" 9, artikel "16" 10]
structure Voorschrift where
  /-- Lid 7: het gaat over arbeid met bijzondere gevaren. -/
  bijzonderGevaar : Bool
  /-- Lid 7 en 9: het is nodig om een verdrag of een besluit van een volkenrechtelijke organisatie uit te voeren. -/
  verdrag : Bool
  /-- Voor wie de maatregel het voorschrift, naast de werkgever, laat gelden. -/
  ookVoor : List Normadressaat
  deriving DecidableEq, Repr

/-- Art. 16 lid 7–10: moet deze persoon het voorschrift naleven? Werkgever en werknemers altijd ("voor zover en op de wijze als … bepaald"); een ander alleen als de maatregel hem noemt en
de wet dat toelaat. -/
@[artikel "16" 7, artikel "16" 8, artikel "16" 9, artikel "16" 10]
def Voorschrift.bindt (v : Voorschrift) (n : Normadressaat) : Bool :=
  match n with
  | .werkgever | .werknemer => true
  | .zelfstandige | .werkgeverDieZelfWerkt | .wieVrijwilligersInzet | .vrijwilliger => v.ookVoor.contains n && (v.bijzonderGevaar || v.verdrag)
  | .eigenaarOfBeheerder => v.ookVoor.contains n
  | .ander => v.ookVoor.contains n && v.verdrag

/-- **Een zelfstandige mag zichzelf in gewone omstandigheden slecht laten zitten.** Regels zonder bijzonder gevaar en zonder verdrag kunnen hem niet binden, ook niet als het besluit hem noemt. -/
theorem zelfstandige_alleenBijGevaar (v : Voorschrift) (hg : v.bijzonderGevaar = false) (hv : v.verdrag = false) : v.bindt .zelfstandige = false ∧ v.bindt .vrijwilliger = false := by
  simp [Voorschrift.bindt, hg, hv]

/-- Art. 27 lid 4 en 28 lid 2: wie voor een eis of een bevel met de werkgever gelijkstaat: iedereen op wie art. 16 lid 7–9 een plicht legt. -/
@[artikel "27" 4, artikel "28" 2, artikel "28a" 1]
def Normadressaat.alsWerkgever (v : Voorschrift) (n : Normadressaat) : Bool := n != .werknemer && v.bindt n

/-- Een vrijwilliger krijgt alleen een eis als het besluit hem aan het voorschrift bindt; een werknemer telt nooit als werkgever. -/
theorem vrijwilliger_eis (g t : Bool) : Normadressaat.vrijwilliger.alsWerkgever ⟨g, t, []⟩ = false ∧ Normadressaat.werknemer.alsWerkgever ⟨g, t, []⟩ = false := ⟨rfl, rfl⟩

/-- Bijzondere arbeid waarvoor een algemene maatregel van bestuur kan afwijken of de wet opzij kan zetten (art. 16 lid 4 en 6). -/
@[artikel "16" 4, artikel "16" 6]
inductive BijzondereArbeid where
  /-- Lid 4 onder a: lucht- en vaartuigen, en voertuigen op weg of spoor. -/ | vervoer
  /-- Lid 4 onder b. -/ | militaireDienst
  /-- Lid 4 onder c. -/ | onderwijs
  /-- Lid 4 onder d. -/ | mijnbouw
  /-- Lid 4 onder e. -/ | economischeZone
  /-- Lid 6 onder b: de burgerlijke openbare dienst. -/ | openbareDienst
  /-- Lid 6 onder c: arbeid in een gevangenis, tbs-kliniek of jeugdinrichting. -/ | inrichting
  deriving DecidableEq, Repr

vereist Mijnbouwwet voor BijzondereArbeid omdat "art. 16 lid 4 onder d: opsporen, winnen en opslaan"
vereist PenitentiaireBeginselenwet voor BijzondereArbeid omdat "art. 16 lid 6 onder c: gevangenis en huis van bewaring"
vereist BeginselenwetVerplegingTerBeschikkingGestelden voor BijzondereArbeid omdat "art. 16 lid 6 onder c: inrichting voor verpleging"
vereist BeginselenwetJustitieleJeugdinrichtingen voor BijzondereArbeid omdat "art. 16 lid 6 onder c: jeugdinrichting"

/-- Wat de maatregel met de wet mag doen. -/
@[artikel "16" 4, artikel "16" 6]
inductive Afwijking where
  /-- Lid 4: de wet geheel of gedeeltelijk niet van toepassing verklaren. -/
  | opzijzetten
  /-- Lid 6: afwijkende of aanvullende regels. -/
  | andereRegels
  deriving DecidableEq, Repr

/-- Art. 16 lid 4 en 6: is deze afwijking mogelijk? -/
@[artikel "16" 4, artikel "16" 6]
def BijzondereArbeid.afwijkingMogelijk : Afwijking → BijzondereArbeid → Bool
  | .opzijzetten, .openbareDienst | .opzijzetten, .inrichting => false
  | _, _ => true

/-- **Wie in de gevangenis werkt, houdt een wet.** Voor gedetineerden en ambtenaren kunnen andere regels komen, maar geen lege plek. Gedetineerden zijn dan ook geen vrijwilligers (art. 1). -/
theorem inrichting_houdtWet (b : BijzondereArbeid) : (b.afwijkingMogelijk .opzijzetten = false ↔ b = .openbareDienst ∨ b = .inrichting) ∧
    b.afwijkingMogelijk .andereRegels = true ∧ (Onbetaalde.mk true true false false .inrichting).werknemer = true := by cases b <;> decide

/-! ## Maatwerk (art. 17) -/

/-- Art. 17: kan van een krachtens de wet vastgestelde bepaling op een andere manier worden voldaan? Het besluit moet dat toelaten, de afspraak staat in een collectieve regeling of is schriftelijk met
de ondernemingsraad of personeelsvertegenwoordiging gemaakt, en de bescherming wordt niet minder (oordeel). -/
@[artikel "17"]
def art17_maatwerk (besluitLaatToe beschermingGelijk : Bool) (bron : Maatwerkbron) (o : Onderneming) : Bool :=
  besluitLaatToe && beschermingGelijk && match bron with | .cao => true | .metOrgaan schriftelijk => schriftelijk && o.medezeggenschap

vereist Arbeidstijdenwet art "1:3" lid 1 voor art17_maatwerk omdat "art. 17: wat een collectieve regeling is"

/-- **Anders mag, minder niet.** Ook een cao kan het beschermingsniveau niet verlagen, en een werkgever zonder medezeggenschap kan niets afspreken buiten de cao om. -/
theorem art17_grenzen (b g s : Bool) (m : Maatwerkbron) (o : Onderneming) (n : Nat) : art17_maatwerk b false m o = false ∧ art17_maatwerk b g (.metOrgaan s) ⟨false, n⟩ = false := by
  constructor
  · simp [art17_maatwerk]
  · cases b <;> cases g <;> cases s <;> rfl

/-! ## Gezondheidsonderzoek (art. 18) -/

/-- Art. 18: de werkgever biedt het onderzoek periodiek aan. Of de werknemer gaat, is aan hem. Het onderzoek zelf is een taak voor een deskundige (art. 14 lid 1 onder c). -/
@[artikel "18"]
def art18_voldaan (periodiekAangeboden _ondergaan : Bool) (d : Arbodeskundige) : Bool := periodiekAangeboden && d.bevoegd

/-- **Een keuring mag de werknemer laten schieten**, tenzij het om werk gaat dat zonder onderzoek is verboden (art. 16 lid 3 onder e). -/
theorem keuring_vrijwillig (d : Arbodeskundige) (h : d.bevoegd = true) : art18_voldaan true false d = true ∧ Verbod.arbeidZonderOnderzoek.toegestaan ⟨true, false, true, true⟩ = false := by
  simp [art18_voldaan, h, Verbod.toegestaan]

/-- Een assistent zonder certificaat kan het onderzoek niet doen. -/
theorem keuring_onbevoegd (a : Bool) : art18_voldaan a true ⟨false, false⟩ = false := by cases a <;> rfl

/-! ## Meer werkgevers op één plek (art. 19) -/

/-- De samenwerking van werkgevers op één plek (art. 19). -/
@[artikel "19" 1, artikel "19" 2]
structure Samenwerking where
  werkgevers : Nat
  doelmatig : Bool
  /-- Lid 2: het werk valt in een aangewezen categorie. -/
  aangewezenCategorie : Bool := false
  begin_ : Dag
  /-- Lid 2: de dag waarop samenwerking, voorzieningen en toezicht op papier stonden. -/
  vastgelegd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 19 lid 1 en 2: de samenwerking is in orde. "Alvorens werkzaamheden … aanvangen": vóór de eerste werkdag. -/
@[artikel "19" 1, artikel "19" 2]
def Samenwerking.inOrde (s : Samenwerking) : Bool :=
  decide (s.werkgevers ≤ 1) || (s.doelmatig && (!s.aangewezenCategorie || s.vastgelegd.any (· < s.begin_)))

/-- Eén aannemer hoeft met niemand af te stemmen; twee aannemers met gevaarlijk werk moeten vooraf iets op papier hebben. -/
theorem samenwerking_papier (d : Bool) (b : Dag) (n : Nat) (h : 1 < n) : (Samenwerking.mk n d true b (some b)).inOrde = false ∧ (Samenwerking.mk 1 d true b none).inOrde = true := by
  simp [Samenwerking.inOrde, Nat.not_le.2 h]

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Aan voorwaarden voldoen helpt alleen bij een voorwaardelijk verbod. -/
theorem verbod_voorwaarden (v : Verbod) (a : Bool) : [Verbod.arbeid, .arbeidOnderVoorwaarden, .stof, .stofOnderVoorwaarden].map (·.toegestaan ⟨a, true, true, false⟩) = [false, a, false, a] ∧
    (v.toegestaan ⟨false, false, true, false⟩ = false) := by cases a <;> cases v <;> decide

/-- Wie door het besluit wordt genoemd, is gebonden als de wet dat toelaat: een eigenaar altijd, een zelfstandige bij gevaar of verdrag, een ander alleen door een verdrag. -/
theorem besluit_noemt (g t : Bool) : let v : Voorschrift := ⟨g, t, [.zelfstandige, .eigenaarOfBeheerder, .ander]⟩
    [Normadressaat.zelfstandige, .eigenaarOfBeheerder, .ander, .vrijwilliger].map v.bindt = [g || t, true, t, false] := by cases g <;> cases t <;> decide

/-- Maatwerk kan pas als het besluit het toelaat, en met de raad alleen schriftelijk. -/
theorem art17_elkeEis (b g s : Bool) (n : Nat) : art17_maatwerk b g .cao ⟨false, n⟩ = (b && g) ∧ art17_maatwerk b g (.metOrgaan s) ⟨true, n⟩ = (b && g && s) := by cases b <;> cases g <;> cases s <;> exact ⟨rfl, rfl⟩

/-- Werkgevers op één plek werken doelmatig samen; bij aangewezen werk staat het de dag ervoor op papier. -/
theorem samenwerking_elkeEis (d a : Bool) (b : Nat) : (Samenwerking.mk 2 d a (b + 1) (some b)).inOrde = d ∧ (Samenwerking.mk 2 d false b none).inOrde = d := by cases d <;> cases a <;> simp [Samenwerking.inOrde]

/-- Zonder periodiek aanbod voldoet de werkgever niet, ook niet als iemand uit zichzelf ging. -/
theorem keuring_aanbod (o : Bool) (d : Arbodeskundige) : art18_voldaan false o d = false := rfl

end Wetgeving.Arbeidsomstandighedenwet
