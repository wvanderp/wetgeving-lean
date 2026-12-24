import Basis.Tijd
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Aanvraag
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen

/-!
# Awb, afdeling 2.3 (art. 2:13–2:17): verkeer langs elektronische weg

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Per 1 januari 2026 is deze afdeling
vervangen; die tekst staat hier niet. <https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Art. 2:13 lid 2: wanneer een bericht niet elektronisch kan worden verzonden. -/
@[artikel "2:13" 2]
structure Art2_13_Beletsel where
  /-- a: dit is bij of krachtens wettelijk voorschrift bepaald. -/
  wettelijkUitgesloten : Bool := false
  /-- b: een vormvoorschrift verzet zich tegen elektronische verzending. -/
  vormvoorschriftVerzetZich : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:13: de elektronische weg kan, mits ook art. 2:14 of 2:15 in acht wordt genomen. -/
@[artikel "2:13" 1, artikel "2:13" 2]
def art2_13_mogelijk (b : Art2_13_Beletsel) : Bool := !b.wettelijkUitgesloten && !b.vormvoorschriftVerzetZich

/-! ## Van bestuursorgaan naar burger -/

/-- Aan wie het bestuursorgaan een bericht zendt (art. 2:14 lid 1 en 2). -/
@[artikel "2:14" 1, artikel "2:14" 2]
inductive Art2_14_Richting where
  /-- Lid 1, per geadresseerde: heeft die kenbaar gemaakt langs deze weg voldoende bereikbaar te zijn? -/
  | geadresseerde (bereikbaarheidKenbaar : Bool)
  /-- Lid 2: niet tot geadresseerden gericht. -/
  | algemeen (ookNietElektronisch wettelijkAnders : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:14 lid 1 en 2: mag het bestuursorgaan zo verzenden? -/
@[artikel "2:14" 1, artikel "2:14" 2]
def art2_14_wegToegestaan : Art2_14_Richting → Bool
  | .geadresseerde kenbaar => kenbaar
  | .algemeen ookNiet anders => ookNiet || anders

/-- Art. 2:13 en 2:14: een elektronische verzending door een bestuursorgaan voldoet aan de wet. Lid 3 eist een manier
die voldoende betrouwbaar en vertrouwelijk is, gelet op aard, inhoud en doel van het bericht (open norm). -/
@[artikel "2:14"]
def art2_14_voldoet (b : Art2_13_Beletsel) (r : Art2_14_Richting) (betrouwbaar vertrouwelijk : Bool) : Bool :=
  art2_13_mogelijk b && art2_14_wegToegestaan r && betrouwbaar && vertrouwelijk

/-- Zonder instemming van de geadresseerde kan niet alleen elektronisch worden verzonden, hoe veilig ook. -/
theorem art2_14_nietKenbaar (b : Art2_13_Beletsel) (x y : Bool) :
    art2_14_voldoet b (.geadresseerde false) x y = false := by simp [art2_14_voldoet, art2_14_wegToegestaan]

/-! ## Van burger naar bestuursorgaan -/

/-- Een elektronisch bericht aan een bestuursorgaan (art. 2:15). -/
@[artikel "2:15"]
structure InkomendBericht where
  /-- Lid 1: het bestuursorgaan heeft kenbaar gemaakt dat deze weg is geopend. -/
  wegGeopend : Bool
  /-- Lid 1, tweede zin: het bericht voldoet aan de nadere eisen, als die zijn gesteld. -/
  voldoetAanNadereEisen : Bool := true
  /-- Lid 2: de gegevens en bescheiden aanvaarden zou onevenredig belasten. -/
  onevenredigeBelasting : Bool := false
  /-- Lid 3: de betrouwbaarheid of vertrouwelijkheid is onvoldoende gewaarborgd. -/
  onvoldoendeGewaarborgd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:13 en 2:15 lid 1: het bericht kan langs deze weg worden verzonden. -/
@[artikel "2:15" 1]
def art2_15_lid1_kanVerzenden (b : Art2_13_Beletsel) (i : InkomendBericht) : Bool :=
  art2_13_mogelijk b && i.wegGeopend && i.voldoetAanNadereEisen

/-- Art. 2:15 lid 2 en 3: het bestuursorgaan kan weigeren, voor zover een van deze gronden zich voordoet. -/
@[artikel "2:15" 2, artikel "2:15" 3]
def art2_15_magWeigeren (i : InkomendBericht) : Bool := i.onevenredigeBelasting || i.onvoldoendeGewaarborgd

/-- Art. 2:15 lid 4: elke weigering op grond van dit artikel wordt zo spoedig mogelijk aan de afzender meegedeeld. -/
@[artikel "2:15" 4]
def art2_15_weigeringInOrde (i : InkomendBericht) (zoSpoedigMogelijkMeegedeeld : Bool) : Bool :=
  art2_15_magWeigeren i && zoSpoedigMogelijkMeegedeeld

/-- Een geweigerde aanvraag levert de grond van art. 4:5 lid 1 onder b op, als het orgaan mocht weigeren. -/
@[artikel "2:15"]
def art2_15_grondArt4_5 (i : InkomendBericht) (geweigerd : Bool) : Art4_5_Grond → Prop
  | .geweigerdOpGrondVanArt2_15 => geweigerd = true ∧ art2_15_magWeigeren i = true
  | _ => False

/-- Na een weigering kan de aanvraag dus pas buiten behandeling blijven als de aanvrager haar mocht aanvullen. -/
theorem art2_15_weigeringEistHerstel (i : InkomendBericht) (g : Bool) (herstel : Prop) (e k : Dag)
    (h : art4_5_buitenbehandelingMogelijk (art2_15_grondArt4_5 i g) herstel e k) :
    art2_15_magWeigeren i = true ∧ herstel := by
  obtain ⟨⟨grond, hg⟩, hh, _⟩ := h
  cases grond <;> simp [art2_15_grondArt4_5] at hg
  exact ⟨hg.2, hh⟩

/-! ## Ondertekening -/

/-- De soorten elektronische handtekening van art. 3 onder 10, 11 en 12 van Verordening (EU) nr. 910/2014. Elke soort is
ook een handtekening van de vorige soort. -/
@[artikel "2:16" 2]
inductive Handtekeningsoort where
  | elektronisch
  | geavanceerd
  | gekwalificeerd
  deriving DecidableEq, Repr

vereist VerordeningEIDAS art "3" voor Handtekeningsoort omdat "lid 2: onderdelen 10, 11 en 12"

/-- `s` is ook een handtekening van de soort `eis`. -/
@[artikel "2:16" 2]
def Handtekeningsoort.voldoetAan (s eis : Handtekeningsoort) : Bool := eis.ctorIdx ≤ s.ctorIdx

/-- Een wettelijk voorschrift over de elektronische handtekening (art. 2:16 lid 2). -/
@[artikel "2:16" 2]
structure Handtekeningvoorschrift where
  soort : Handtekeningsoort
  /-- De veiligheid en betrouwbaarheid van het bericht en het doel ervan maken het voorschrift noodzakelijk. -/
  noodzakelijk : Bool
  aanvullendeEisen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:16 lid 2: zo'n voorschrift is toegestaan. Aanvullende eisen kunnen niet bij een geavanceerde of
gekwalificeerde handtekening. -/
@[artikel "2:16" 2]
def art2_16_lid2_toegestaan (v : Handtekeningvoorschrift) : Bool :=
  v.noodzakelijk && (!v.aanvullendeEisen || v.soort == .elektronisch)

/-- Art. 2:16: aan het vereiste van ondertekening is voldaan. `betrouwbaar` is lid 1: de gebruikte methode is voldoende
betrouwbaar, gelet op aard, inhoud en doel. Geldt een voorschrift van lid 2, dan moet de soort kloppen en aan
aanvullende eisen zijn voldaan. -/
@[artikel "2:16" 1, artikel "2:16" 2]
def art2_16_ondertekend (betrouwbaar : Bool) (s : Handtekeningsoort)
    (voorschrift : Option Handtekeningvoorschrift := none) (aanvullendVoldaan : Bool := true) : Bool :=
  betrouwbaar && voorschrift.all fun v => s.voldoetAan v.soort && (!v.aanvullendeEisen || aanvullendVoldaan)

/-- Een gekwalificeerde handtekening voldoet aan elke voorgeschreven soort. -/
theorem art2_16_gekwalificeerdVoldoet (v : Handtekeningvoorschrift) (h : v.aanvullendeEisen = false) :
    art2_16_ondertekend true .gekwalificeerd (some v) = true := by
  cases v with | mk s _ a => cases s <;> simp_all [art2_16_ondertekend, Handtekeningsoort.voldoetAan] <;> decide

/-! ## Tijdstip van verzending en ontvangst -/

/-- De weg die een bericht van een bestuursorgaan aflegt (art. 2:17 lid 1). `T` is het soort tijdstip. -/
@[artikel "2:17" 1]
inductive Verzendweg (T : Type) where
  /-- Het bereikt een systeem voor gegevensverwerking waarvoor het bestuursorgaan geen verantwoordelijkheid draagt. -/
  | anderSysteem (bereikt : T)
  /-- Afzender en geadresseerde gebruiken hetzelfde systeem; het bericht wordt toegankelijk voor de geadresseerde. -/
  | zelfdeSysteem (toegankelijk : T)
  deriving DecidableEq, Repr

/-- Art. 2:17 lid 1: het tijdstip waarop een bericht door een bestuursorgaan is verzonden. -/
@[artikel "2:17" 1]
def art2_17_lid1_verzonden {T : Type} : Verzendweg T → T
  | .anderSysteem t | .zelfdeSysteem t => t

/-- Art. 2:17 lid 2: een bericht aan een bestuursorgaan is ontvangen zodra het diens systeem heeft bereikt. Wanneer
iemand het opent, doet er niet toe. Zo wordt een bezwaarschrift een `Indiening` voor art. 6:9, zonder terpostbezorging. -/
@[artikel "2:17" 2]
def art2_17_lid2_indiening (systeemBereikt : Dag) : Indiening := { ontvangen := systeemBereikt }

/-- Voor een elektronisch bezwaarschrift geldt de extra week van art. 6:9 lid 2 niet: het moet het systeem uiterlijk op de
laatste dag hebben bereikt. -/
theorem art2_17_geenExtraWeek (laatsteDag bereikt : Dag) :
    art6_9_tijdig laatsteDag (art2_17_lid2_indiening bereikt) = decide (bereikt ≤ laatsteDag) := by
  simp [art6_9_tijdig, art2_17_lid2_indiening]
  rfl

end Wetgeving.Awb
