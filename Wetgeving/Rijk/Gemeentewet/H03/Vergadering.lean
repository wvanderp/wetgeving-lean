import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H03.Wethouders

/-!
# Gemeentewet, hoofdstuk III: de vergadering van het college (art. 52–60)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

De onschendbaarheid (art. 57) en de besluitenlijst (art. 60 lid 3) staan in `H02/Vergadering.lean`.
-/

namespace Wetgeving.Gemeentewet

/-- Art. 52: het college stelt zijn eigen reglement van orde vast en stuurt het aan de raad. Goedkeuren hoeft de raad het niet. -/
@[artikel "52"]
def art52_reglementGeldt (vastgesteldDoor : Orgaan) : Bool := vastgesteldDoor == .college

/-- Art. 53: de burgemeester bepaalt dag, plaats en tijd binnen wat het college heeft bepaald, en maakt die bekend als de vergadering
openbaar is. -/
@[artikel "53" 1, artikel "53" 2]
def art53_inOrde (doorBurgemeester binnenBepalingCollege openbaar bekendgemaakt : Bool) : Bool :=
  doorBurgemeester && binnenBepalingCollege && (!openbaar || bekendgemaakt)

/-- Wat de burgemeester als bewaker van de eenheid van het beleid kan (art. 53a). -/
@[artikel "53a" 1, artikel "53a" 2, artikel "53a" 3]
inductive Art53a_Middel where
  /-- Lid 2: een onderwerp aan de agenda toevoegen. -/
  | agenderen
  /-- Lid 3: een eigen voorstel doen over een geagendeerd onderwerp. -/
  | eigenVoorstel (geagendeerd : Bool)
  /-- Een onderwerp van de agenda halen: dat geeft het artikel hem niet. -/
  | vanAgendaHalen
  deriving DecidableEq, Repr

@[inherit_doc Art53a_Middel, artikel "53a" 2, artikel "53a" 3]
def Art53a_Middel.toegestaan : Art53a_Middel → Bool
  | .agenderen => true
  | .eigenVoorstel g => g
  | .vanAgendaHalen => false

/-- Een onderwerp dat niet op de agenda staat, kan hij eerst toevoegen; daarna mag hij er een eigen voorstel over doen. -/
example : (Art53a_Middel.eigenVoorstel false).toegestaan = false ∧ Art53a_Middel.agenderen.toegestaan = true ∧
    (Art53a_Middel.eigenVoorstel true).toegestaan = true := by decide

/-- Art. 54: het college vergadert besloten, tenzij het zelf (bijvoorbeeld in zijn reglement van orde) anders bepaalt. Bij de raad is het
omgekeerd (art. 23 lid 1). -/
@[artikel "54" 1, artikel "54" 2]
def art54_besloten (collegeBepaaltOpenbaar : Bool) : Bool := !collegeBepaaltOpenbaar

/-- Zonder nader besluit is de raad openbaar en het college besloten. -/
theorem art54_omgekeerdAanRaad (deuren : Bool) : art23_besloten deuren false = false ∧ art54_besloten false = true := by
  cases deuren <;> decide

/-- Art. 56 lid 1: "ten minste de helft" van de zitting hebbende leden. In de raad moet het "meer dan de helft" zijn. -/
@[artikel "56" 1]
def art56_quorum (zitting aanwezig : Nat) : Bool := decide (zitting ≤ 2 * aanwezig)

/-- Het verschil met de raad bestaat alleen als precies de helft er is, dus bij een even aantal leden. -/
theorem art56_naastArt20 (z a : Nat) : (art56_quorum z a = true ∧ art20_quorum z a = false) ↔ z = 2 * a := by
  simp only [art56_quorum, art20_quorum, decide_eq_true_eq, decide_eq_false_iff_not]; omega

/-- Art. 56 lid 1–3: mag het college over het onderwerp beraadslagen en besluiten? In de opnieuw belegde vergadering vervalt het quorum
voor de onderwerpen van de eerste. Een tussentijd van 24 uur, zoals art. 20 lid 2 voor de raad, noemt art. 56 niet. -/
@[artikel "56" 1, artikel "56" 2, artikel "56" 3]
def art56_magBehandelen (opnieuwBelegdMetVerwijzing onderwerpVanEerste : Bool) (zitting aanwezig : Nat) : Bool :=
  (opnieuwBelegdMetVerwijzing && onderwerpVanEerste) || art56_quorum zitting aanwezig

/-- Art. 58: bij het college gelden art. 28 lid 1–4 en art. 30. Lid 5 van art. 28 (de toelating na een verkiezing) niet, dus wie zich
moet onthouden, moet dat altijd. -/
@[artikel "58"]
def art58_moetOnthouden (b : Art28_Band) : Bool := { b with toelatingNaPeriodiekeVerkiezing := false }.moetOnthouden

/-- Een stemming in het college; ook de burgemeester stemt mee, want hij is lid (art. 34). -/
@[artikel "59"]
structure Collegestemming where
  voor : Nat
  tegen : Nat
  deriving DecidableEq, Repr

/-- Art. 58 met art. 30: de volstrekte meerderheid. -/
@[artikel "58"]
def Collegestemming.meerderheid (s : Collegestemming) : Bool :=
  art30_meerderheid { leden := 0, zitting := 0, voor := s.voor, tegen := s.tegen }

/-- Art. 58 en 59: de uitkomst van een stemming over een zaak. Bij staking wordt opnieuw gestemd; staken de stemmen weer, dan beslist de
stem van de voorzitter. Een stemming over personen voor een benoeming, voordracht of aanbeveling valt erbuiten. -/
@[artikel "59" 1, artikel "59" 2]
def art59_aangenomen (eerste tweede : Collegestemming) (voorzitterVoor : Bool) : Bool :=
  if eerste.voor ≠ eerste.tegen then eerste.meerderheid
  else if tweede.voor ≠ tweede.tegen then tweede.meerderheid
  else voorzitterVoor

/-- In het college geeft de burgemeester bij blijvende staking de doorslag. In de raad stemt hij niet eens mee, en is het voorstel dan
verworpen (art. 32 lid 5). -/
example : art59_aangenomen ⟨3, 3⟩ ⟨3, 3⟩ true = true ∧ art59_aangenomen ⟨3, 3⟩ ⟨3, 3⟩ false = false ∧
    art32_uitkomst { leden := 7, zitting := 6, voor := 3, tegen := 3 } true = .nietAangenomen := by decide

/-- De voorzitter hoeft alleen te beslissen als twee keer evenveel leden voor als tegen waren. -/
theorem art59_voorzitterAlleenBijStaking (e t : Collegestemming)
    (h : art59_aangenomen e t true ≠ art59_aangenomen e t false) : e.voor = e.tegen ∧ t.voor = t.tegen := by
  unfold art59_aangenomen at h
  split at h
  · exact absurd rfl h
  · split at h
    · exact absurd rfl h
    · omega

/-- Wie een collegestuk ondertekent (art. 59a). -/
@[artikel "59a" 1, artikel "59a" 2]
inductive Collegeondertekenaar where
  | burgemeester
  /-- Lid 2: met toestemming van het college opgedragen. -/
  | anderLidCollege | secretaris | andereAmbtenaar
  deriving DecidableEq, Repr

/-- Art. 59a: is het stuk goed ondertekend? Tekent een ambtenaar namens hem, dan vervalt de medeondertekening; tekent een wethouder, dan
niet. -/
@[artikel "59a" 1, artikel "59a" 2, artikel "59a" 3]
def art59a_geldig (o : Collegeondertekenaar) (collegeStondToe medeondertekendDoorSecretaris : Bool) : Bool :=
  match o with
  | .burgemeester => medeondertekendDoorSecretaris
  | .anderLidCollege => collegeStondToe && medeondertekendDoorSecretaris
  | .secretaris | .andereAmbtenaar => collegeStondToe

/-- Hoe raadsleden van beslissingen van college (art. 60) en burgemeester (art. 81) horen. -/
@[artikel "60" 1, artikel "81" 1]
inductive Mededelingswijze where
  | kennisgeving
  /-- De raad bepaalde dat ter inzage leggen genoeg is. -/
  | terinzagelegging
  /-- De raad regelde niets voor deze beslissing. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 60 lid 1 en 2 en 81 lid 1 en 2: moet dit worden meegedeeld of ter inzage gelegd? Niet bij strijd met het openbaar belang. -/
@[artikel "60" 1, artikel "60" 2, artikel "81" 1, artikel "81" 2]
def moetMeedelen (geregeld : Mededelingswijze) (strijdMetOpenbaarBelang : Bool) : Bool :=
  geregeld != .geen && !strijdMetOpenbaarBelang

end Wetgeving.Gemeentewet
