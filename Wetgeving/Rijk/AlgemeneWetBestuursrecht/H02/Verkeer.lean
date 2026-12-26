import Basis.Verwijzing

/-!
# Awb, afdeling 2.1 (art. 2:1–2:6): verkeer tussen burgers en bestuursorganen

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-- Art. 2:1 lid 1: het bestuursorgaan zorgt voor passende ondersteuning bij het verkeer met dat orgaan. Wat passend is,
is een open norm. -/
@[artikel "2:1" 1]
def art2_1_lid1_voldaan (ondersteuningNodig passendOndersteund : Bool) : Bool :=
  !ondersteuningNodig || passendOndersteund

/-- Art. 2:1 lid 2: ieder kan zich laten bijstaan of door een gemachtigde laten vertegenwoordigen. -/
@[artikel "2:1" 2]
inductive Hulprol where
  | bijstand
  | gemachtigde
  deriving DecidableEq, Repr

/-- Degene die bijstaat of vertegenwoordigt. -/
@[artikel "2:1" 2, artikel "2:2"]
structure Hulppersoon where
  rol : Hulprol
  advocaat : Bool := false
  /-- Art. 2:2 lid 1: tegen de persoon bestaan ernstige bezwaren (open norm). -/
  ernstigeBezwaren : Bool := false
  deriving DecidableEq, Repr

vereist Advocatenwet art "1" lid 1 voor Hulppersoon omdat "art. 2:2 lid 3: wie advocaat is"

/-- Art. 2:2 lid 1 en 3: het bestuursorgaan kan iemand met ernstige bezwaren weigeren, maar een advocaat nooit. -/
@[artikel "2:2" 1, artikel "2:2" 3]
def art2_2_magWeigeren (h : Hulppersoon) : Bool := h.ernstigeBezwaren && !h.advocaat

/-- Art. 2:2 lid 2: zowel de belanghebbende als de geweigerde persoon krijgt onverwijld schriftelijk bericht. -/
@[artikel "2:2" 2]
def art2_2_lid2_kennisgegeven (belanghebbende persoon : Bool) : Bool := belanghebbende && persoon

/-- Art. 2:1 lid 3: alleen van een gemachtigde kan een schriftelijke machtiging worden verlangd. -/
@[artikel "2:1" 3]
def art2_1_lid3_machtigingInOrde (h : Hulppersoon) (verlangd overgelegd : Bool) : Bool :=
  h.rol == .bijstand || !verlangd || overgelegd

/-- Art. 2:1 en 2:2: de hulppersoon kan optreden, tenzij hij bevoegd is geweigerd of een verlangde machtiging
ontbreekt. -/
@[artikel "2:1", artikel "2:2"]
def art2_1_kanOptreden (h : Hulppersoon) (geweigerd machtigingVerlangd machtigingOvergelegd : Bool) : Bool :=
  !(geweigerd && art2_2_magWeigeren h) && art2_1_lid3_machtigingInOrde h machtigingVerlangd machtigingOvergelegd

/-- Afdeling 2.1 maakt voor een advocaat wel een uitzondering op het weigeren, maar niet op de machtiging. -/
theorem art2_1_advocaat (h : Hulppersoon) (ha : h.advocaat = true) (g v o : Bool) :
    art2_1_kanOptreden h g v o = art2_1_lid3_machtigingInOrde h v o := by
  simp [art2_1_kanOptreden, art2_2_magWeigeren, ha]

/-- Wat het bestuursorgaan met een ingekomen bericht moet doen (art. 2:3). `O` zijn de bestuursorganen. -/
@[artikel "2:3"]
inductive Art2_3_Afhandeling (O : Type) where
  | behandelen
  /-- Lid 1: onverwijld, met gelijktijdige mededeling aan de afzender. -/
  | doorzenden (naar : O)
  /-- Lid 2: zo spoedig mogelijk, aan de afzender. -/
  | terugzenden
  /-- Lid 3: een elektronisch bericht waaruit niet blijkt aan wie het moet worden gezonden. -/
  | geenPlicht
  deriving DecidableEq, Repr

/-- Art. 2:3: `kennelijkBevoegd` is het andere bestuursorgaan dat kennelijk bevoegd is, als dat er is. Lid 1 gaat voor:
terugzenden komt pas in beeld als niet wordt doorgezonden. `elektronischZonderAdres` is lid 3: het bericht is elektronisch
ontvangen en zonder nadere bewerking blijkt niet aan wie het moet worden door- of teruggezonden. -/
@[artikel "2:3" 1, artikel "2:3" 2, artikel "2:3" 3]
def art2_3_afhandeling {O : Type} (kennelijkBevoegd : Option O) (voorHemBestemd : Bool)
    (elektronischZonderAdres : Bool := false) : Art2_3_Afhandeling O :=
  match kennelijkBevoegd with
  | some o => if elektronischZonderAdres then .geenPlicht else .doorzenden o
  | none => if voorHemBestemd then .behandelen else if elektronischZonderAdres then .geenPlicht else .terugzenden

/-- Is kennelijk een ander orgaan bevoegd, dan mag een bericht op papier nooit alleen worden teruggestuurd. -/
theorem art2_3_nietTerugBijBevoegdOrgaan {O : Type} (o : O) (b : Bool) :
    art2_3_afhandeling (some o) b = .doorzenden o := rfl

/-- Lid 3 neemt alleen de plicht tot doorzenden of terugzenden weg. Wat voor het orgaan zelf is bestemd, moet het ook bij
elektronische ontvangst behandelen. -/
theorem art2_3_lid3_alleenDoorzendplicht {O : Type} (b : Bool) :
    art2_3_afhandeling (none : Option O) true b = .behandelen := rfl

/-- Iemand die tot het bestuursorgaan behoort of daarvoor werkt (art. 2:4 lid 2). -/
@[artikel "2:4" 2]
structure Art2_4_Medewerker where
  persoonlijkBelang : Bool
  beinvloedtBesluitvorming : Bool
  deriving DecidableEq, Repr

/-- Art. 2:4: het orgaan is zelf niet vooringenomen (lid 1, open norm) en waakt ertegen dat iemand met een persoonlijk
belang de besluitvorming beïnvloedt (lid 2). Lid 2 is hier streng gelezen, als een verplichting om dat resultaat te
bereiken; volgens een ruimere lezing is genoeg dat het orgaan zich er voldoende voor heeft ingespannen. -/
@[artikel "2:4" 1, artikel "2:4" 2]
def art2_4_nageleefd (vooringenomen : Bool) (medewerkers : List Art2_4_Medewerker) : Bool :=
  !vooringenomen && medewerkers.all fun m => !(m.persoonlijkBelang && m.beinvloedtBesluitvorming)

/-- Hoe iemand bij de uitvoering van een bestuurstaak is betrokken (art. 2:5). -/
@[artikel "2:5"]
inductive Art2_5_Betrokkenheid where
  /-- Lid 1: betrokken bij de uitvoering van de taak van een bestuursorgaan. -/
  | uitvoering
  /-- Lid 2, eerste geval: een instelling die door het bestuursorgaan wordt betrokken, of wie daarbij werkt. -/
  | betrokkenInstelling
  /-- Lid 2, tweede geval: een instelling met een bij of krachtens de wet toegekende taak, of wie daarbij werkt. -/
  | instellingMetWettelijkeTaak
  | geen
  deriving DecidableEq, Repr

/-- Iemand die over gegevens beschikt. -/
@[artikel "2:5" 1]
structure Art2_5_Situatie where
  betrokkenheid : Art2_5_Betrokkenheid
  /-- Hij kreeg de gegevens bij die uitvoering. -/
  daarbijVerkregen : Bool
  /-- Hij kent het vertrouwelijke karakter of moet het redelijkerwijs vermoeden. -/
  vertrouwelijkKenbaar : Bool
  /-- Voor hem geldt al een geheimhoudingsplicht uit hoofde van ambt, beroep of wettelijk voorschrift. -/
  andereGeheimhoudingsplicht : Bool
  /-- Een wettelijk voorschrift verplicht hem tot mededeling. -/
  verplichtTotMededeling : Bool
  /-- Uit zijn taak vloeit de noodzaak tot mededeling voort. -/
  taakNoodzaaktMededeling : Bool
  deriving DecidableEq, Repr

/-- Art. 2:5: de geheimhoudingsplicht van dit artikel geldt voor deze persoon en deze gegevens. -/
@[artikel "2:5" 1, artikel "2:5" 2]
def art2_5_plichtGeldt (s : Art2_5_Situatie) : Bool :=
  s.betrokkenheid != .geen && s.daarbijVerkregen && s.vertrouwelijkKenbaar && !s.andereGeheimhoudingsplicht

/-- Art. 2:5 lid 1, slot: mededeling is in strijd met dit artikel, tenzij een voorschrift haar eist of de taak haar
noodzakelijk maakt. -/
@[artikel "2:5" 1]
def art2_5_mededelingVerboden (s : Art2_5_Situatie) : Bool :=
  art2_5_plichtGeldt s && !s.verplichtTotMededeling && !s.taakNoodzaaktMededeling

/-- Art. 2:5 vult alleen aan. Wie al een andere geheimhoudingsplicht heeft, zoals een arts, valt er niet onder; of hij
iets mag meedelen, volgt dan uit die andere plicht. -/
theorem art2_5_aanvullend (s : Art2_5_Situatie) (h : s.andereGeheimhoudingsplicht = true) :
    art2_5_mededelingVerboden s = false := by simp [art2_5_mededelingVerboden, art2_5_plichtGeldt, h]

/-- De taal die een bestuursorgaan gebruikt. -/
@[artikel "2:6"]
inductive Taal where
  | nederlands
  | andere (naam : String)
  deriving DecidableEq, Repr

/-- Art. 2:6: het Nederlands, tenzij een wettelijk voorschrift anders bepaalt (lid 1; `voorgeschreven` zegt dan welke
talen mogen). Een andere taal mag ook als dat doelmatiger is en derden niet onevenredig schaadt (lid 2). -/
@[artikel "2:6" 1, artikel "2:6" 2]
def art2_6_magGebruiken (voorgeschreven : Option (Taal → Bool)) (doelmatiger derdenOnevenredigGeschaad : Bool)
    (t : Taal) : Bool :=
  match voorgeschreven with
  | some mag => mag t || (t != .nederlands && doelmatiger && !derdenOnevenredigGeschaad)
  | none => t == .nederlands || (doelmatiger && !derdenOnevenredigGeschaad)

/-- Zonder bijzonder voorschrift mag het Nederlands altijd. -/
theorem art2_6_nederlandsMagAltijd (d g : Bool) : art2_6_magGebruiken none d g .nederlands = true := by
  simp [art2_6_magGebruiken]

end Wetgeving.Awb
