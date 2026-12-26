import Wetgeving.Rijk.Gemeentewet.H03.Vergadering
import Wetgeving.Rijk.Provinciewet.H03.Gedeputeerden

/-!
# Provinciewet, hoofdstuk III: de vergadering van gedeputeerde staten (art. 52–60)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De onschendbaarheid (art. 57) en de besluitenlijst (art. 60 lid 3) staan in `H02/Vergadering.lean`. Art. 55 is vervallen.
-/

namespace Wetgeving.Provinciewet

/-- Art. 52: gedeputeerde staten stellen hun reglement van orde zelf vast; provinciale staten krijgen het toegezonden, maar keuren het niet goed. -/
@[artikel "52"]
def art52_reglementGeldt (vastgesteldDoor : Orgaan) : Bool := vastgesteldDoor == .gedeputeerdeStaten

/-- Provinciale staten en gedeputeerde staten hebben elk hun eigen reglement: geen orgaan stelt dat van het ander vast. -/
theorem art52_naastArt16 (o : Orgaan) : (art52_reglementGeldt o = true ↔ o = .gedeputeerdeStaten) ∧ art52_reglementGeldt art16_vaststeller = false := by cases o <;> decide

/-- Art. 53: de commissaris bepaalt dag, plaats en tijd binnen wat gedeputeerde staten bepaalden, en maakt die bekend als de vergadering openbaar is. -/
@[artikel "53" 1, artikel "53" 2]
def art53_inOrde (doorCommissaris binnenBepalingCollege openbaar bekendgemaakt : Bool) : Bool := doorCommissaris && binnenBepalingCollege && (!openbaar || bekendgemaakt)

/-- Art. 53a: de commissaris bevordert de eenheid van het beleid (lid 1). Hij kan onderwerpen agenderen (lid 2) en over geagendeerde onderwerpen een eigen voorstel doen (lid 3); een onderwerp van de
agenda halen staat er niet bij. -/
@[artikel "53a" 1, artikel "53a" 2, artikel "53a" 3]
def art53a_toegestaan : Gemeentewet.Art53a_Middel → Bool
  | .agenderen => true
  | .eigenVoorstel geagendeerd => geagendeerd
  | .vanAgendaHalen => false

/-- Art. 54: gedeputeerde staten vergaderen besloten, tenzij zij zelf (bijvoorbeeld in hun reglement van orde) anders bepalen. -/
@[artikel "54" 1, artikel "54" 2]
def art54_besloten (bepaaltOpenbaar : Bool) : Bool := !bepaaltOpenbaar

/-- Zonder nader besluit zijn provinciale staten openbaar en gedeputeerde staten besloten. -/
theorem art54_omgekeerd (deuren : Bool) : art23_besloten deuren false = false ∧ art54_besloten false = true ∧ art54_besloten true = false := by cases deuren <;> decide

/-- Art. 56 lid 1: "ten minste de helft" van de zitting hebbende leden; in provinciale staten moet het "meer dan de helft" zijn. -/
@[artikel "56" 1]
def art56_quorum (zitting aanwezig : Nat) : Bool := decide (zitting ≤ 2 * aanwezig)

/-- Art. 56 lid 1–3: mogen gedeputeerde staten het onderwerp behandelen? In de opnieuw belegde vergadering vervalt het quorum voor de onderwerpen van de eerste. -/
@[artikel "56" 1, artikel "56" 2, artikel "56" 3]
def art56_magBehandelen (opnieuwBelegdMetVerwijzing onderwerpVanEerste : Bool) (zitting aanwezig : Nat) : Bool :=
  (opnieuwBelegdMetVerwijzing && onderwerpVanEerste) || art56_quorum zitting aanwezig

/-- Alleen bij precies de helft verschilt het quorum van dat van provinciale staten. -/
theorem art56_naastArt20 (z a : Nat) : (art56_quorum z a = true ∧ art20_quorum z a = false) ↔ z = 2 * a := by
  simp only [art56_quorum, art20_quorum, decide_eq_true_eq, decide_eq_false_iff_not]; omega

/-- Art. 58: art. 28 lid 1–4 geldt ook hier. Lid 5, over de toelating na een verkiezing, niet: wie zich moet onthouden, moet dat altijd. -/
@[artikel "58"]
def art58_moetOnthouden (b : Gemeentewet.Art28_Band) : Bool := art28_moetOnthouden { b with toelatingNaPeriodiekeVerkiezing := false }

/-- Art. 58 met art. 30: de volstrekte meerderheid van de uitgebrachte stemmen; de commissaris stemt mee. -/
@[artikel "58"]
def meerderheidGS (s : Gemeentewet.Collegestemming) : Bool := art30_meerderheid { leden := 0, zitting := 0, voor := s.voor, tegen := s.tegen }

/-- Art. 59: staken de stemmen over een zaak, dan wordt opnieuw gestemd; staken zij weer, dan beslist de stem van de voorzitter. -/
@[artikel "59" 1, artikel "59" 2]
def art59_aangenomen (eerste tweede : Gemeentewet.Collegestemming) (voorzitterVoor : Bool) : Bool :=
  if eerste.voor = eerste.tegen then (if tweede.voor = tweede.tegen then voorzitterVoor else meerderheidGS tweede) else meerderheidGS eerste

/-- **Bij staking beslist de commissaris in gedeputeerde staten, terwijl het voorstel in provinciale staten dan verworpen is.** -/
theorem art59_doorslag : art59_aangenomen ⟨3, 3⟩ ⟨3, 3⟩ true = true ∧ art59_aangenomen ⟨3, 3⟩ ⟨3, 3⟩ false = false ∧ art59_aangenomen ⟨3, 3⟩ ⟨4, 2⟩ false = true ∧
    art59_aangenomen ⟨4, 2⟩ ⟨0, 6⟩ false = true ∧ art32_uitkomst { leden := 39, zitting := 38, voor := 19, tegen := 19 } true = .nietAangenomen := by decide

/-- Art. 59a: een stuk van gedeputeerde staten is getekend door de commissaris, met medeondertekening door de secretaris. Mag een ander lid tekenen, dan blijft die nodig; bij de secretaris of
een andere ambtenaar vervalt zij. -/
@[artikel "59a" 1, artikel "59a" 2, artikel "59a" 3]
def art59a_geldig (o : Gemeentewet.Collegeondertekenaar) (toegestaan medeondertekendDoorSecretaris : Bool) : Bool :=
  match o with
  | .burgemeester => medeondertekendDoorSecretaris
  | .anderLidCollege => toegestaan && medeondertekendDoorSecretaris
  | .secretaris | .andereAmbtenaar => toegestaan

/-- Art. 60 lid 1 en 2 en 79: moet een beslissing van gedeputeerde staten of de commissaris aan de statenleden worden meegedeeld of ter inzage gelegd? Als provinciale staten dat regelden, en niet bij
strijd met het openbaar belang. -/
@[artikel "60" 1, artikel "60" 2, artikel "79" 1, artikel "79" 2]
def moetMeedelen (geregeld : Gemeentewet.Mededelingswijze) (strijdMetOpenbaarBelang : Bool) : Bool :=
  match geregeld with
  | .geen => false
  | .kennisgeving | .terinzagelegging => !strijdMetOpenbaarBelang

end Wetgeving.Provinciewet
