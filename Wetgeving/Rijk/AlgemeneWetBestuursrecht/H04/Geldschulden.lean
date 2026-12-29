import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrekening
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, afdeling 4.4.1 (art. 4:85–4:96): geldschulden, vaststelling en betaling

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

De schuldenaar kan de burger zijn of het bestuursorgaan zelf. Bedragen zijn in hele euro's; de wet rekent in euro's en
centen, dus wie met centen wil rekenen, geeft overal centen mee. De bedragen van art. 4:98 en 4:113 staan in euro's.
-/

namespace Wetgeving.Awb

/-- Waaruit een geldschuld voortvloeit (art. 4:85). -/
@[artikel "4:85"]
inductive Geldschuldbron where
  /-- Lid 1 onder a: een wettelijk voorschrift dat betaling uitsluitend aan of door een bestuursorgaan regelt. -/
  | voorschriftVoorBestuursorgaan
  /-- Lid 1 onder b: een besluit waartegen bezwaar of beroep openstaat. -/
  | vatbaarBesluit
  /-- Lid 2: betaling voor het in behandeling nemen van een aanvraag, zoals leges. -/
  | behandelingAanvraag
  /-- Lid 3: opgelegd bij uitspraak van de bestuursrechter. -/
  | uitspraakBestuursrechter
  | anders
  deriving DecidableEq, Repr

/-- Art. 4:85: titel 4.4 geldt voor deze schuld. -/
@[artikel "4:85" 1, artikel "4:85" 2, artikel "4:85" 3]
def titel4_4_geldt : Geldschuldbron → Bool
  | .voorschriftVoorBestuursorgaan | .vatbaarBesluit => true
  | .behandelingAanvraag | .uitspraakBestuursrechter | .anders => false

/-- Wie moet betalen. -/
inductive Schuldenaar where
  | bestuursorgaan | wederpartij
  deriving DecidableEq, Repr

/-- De beschikking die de betalingsverplichting vaststelt (art. 4:86). -/
@[artikel "4:86"]
structure Betalingsbeschikking where
  bekendgemaakt : Dag
  /-- Lid 2 onder a. -/
  geldsomVermeld : Bool
  /-- Lid 2 onder b. -/
  termijnVermeld : Bool
  /-- Art. 4:87 lid 1: de beschikking noemt een later tijdstip dan zes weken. -/
  laterTijdstip : Option Dag := none
  deriving DecidableEq, Repr

@[artikel "4:86" 1, artikel "4:86" 2]
def Betalingsbeschikking.volledig (b : Betalingsbeschikking) : Bool := b.geldsomVermeld && b.termijnVermeld

/-- Art. 4:87: de laatste dag om te betalen. Een andere termijn bij of krachtens wettelijk voorschrift gaat voor (lid
2). Anders geldt zes weken na de bekendmaking, of het latere tijdstip uit de beschikking. Een vroeger tijdstip in de
beschikking werkt niet. -/
@[artikel "4:87" 1, artikel "4:87" 2]
def art4_87_laatsteDag (bijVoorschrift : Option Dag) (b : Betalingsbeschikking) : Option Dag :=
  bijVoorschrift <|> (AlgemeneTermijnenwet.einddag b.bekendgemaakt (.weken 6)).map fun d =>
    max d (b.laterTijdstip.getD 0)

/-- Bekendgemaakt op 9 februari 2024: betalen kan tot en met vrijdag 22 maart. Dat de beschikking 1 maart noemt,
verandert niets. -/
example : (art4_87_laatsteDag none ⟨Datum.nr ⟨2024, 2, 9⟩, true, true, some (Datum.nr ⟨2024, 3, 1⟩)⟩).map
    Kalender.datumVan = some ⟨2024, 3, 22⟩ := by set_option maxRecDepth 8000 in decide

/-- Een geldschuld zonder beschikking (art. 4:88). -/
@[artikel "4:88"]
structure Art4_88_Rechtstreeks where
  /-- Lid 1: het wettelijk voorschrift bepaalt dat zonder beschikking moet worden betaald. -/
  bijVoorschrift : Bool
  /-- Lid 2: het bepaalt ook de termijn. -/
  termijnBepaald : Bool
  deriving DecidableEq, Repr

/-- Art. 4:86 lid 1 en 4:88 lid 1 en 2: er is een verplichting tot betaling: vastgesteld bij beschikking, of
rechtstreeks uit het voorschrift. -/
@[artikel "4:86" 1, artikel "4:88" 1, artikel "4:88" 2]
def art4_86_88_verplichting (bijBeschikking : Bool) (r : Option Art4_88_Rechtstreeks) : Bool :=
  bijBeschikking || r.any fun r => r.bijVoorschrift && r.termijnBepaald

/-- Art. 4:88 lid 3: vraagt de belanghebbende er binnen redelijke termijn om, dan stelt het bestuursorgaan zijn eigen
betalingsplicht alsnog bij beschikking vast. Dit geldt niet voor schulden aan het bestuursorgaan. -/
@[artikel "4:88" 3]
def art4_88_lid3_alsnogBeschikking (schuldenaar : Schuldenaar) (binnenRedelijkeTermijnVerzocht : Bool) : Bool :=
  schuldenaar == .bestuursorgaan && binnenRedelijkeTermijnVerzocht

/-- Hoe is betaald (art. 4:89 en 4:90). -/
@[artikel "4:89", artikel "4:90"]
structure Betaling where
  /-- Girale betaling op de rekening die de schuldeiser daarvoor heeft bestemd. -/
  opBestemdeRekening : Bool
  inEuro : Bool := true
  /-- De dag waarop de rekening van de schuldeiser is gecrediteerd, of waarop contant is betaald. -/
  ontvangen : Dag
  deriving DecidableEq, Repr

/-- Afwijkingen die bij wettelijk voorschrift of besluit zijn toegestaan. -/
structure Betalingsafwijking where
  /-- Art. 4:89 lid 1: een voorschrift laat een andere wijze toe. -/
  andereWijze : Bool := false
  /-- Art. 4:90 lid 1: girale betaling is volgens het bestuursorgaan bezwaarlijk. -/
  giraalBezwaarlijk : Bool := false
  /-- Art. 4:89 lid 2: een voorschrift of besluit laat een andere munt toe. -/
  andereMunt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:89 lid 1 en 2 en 4:90 lid 1: zo mag worden betaald. -/
@[artikel "4:89" 1, artikel "4:89" 2, artikel "4:90" 1]
def Betaling.toegestaan (a : Betalingsafwijking) (b : Betaling) : Bool :=
  (b.opBestemdeRekening || a.andereWijze || a.giraalBezwaarlijk) && (b.inEuro || a.andereMunt)

/-- Art. 4:89 lid 3: betaald is op de dag waarop de schuldeiser het geld op zijn rekening heeft, niet op de dag van de
overschrijving. -/
@[artikel "4:89" 3]
def Betaling.tijdig (laatsteDag : Dag) (b : Betaling) : Bool := decide (b.ontvangen ≤ laatsteDag)

/-- Art. 4:89 lid 4: aan wie moet worden betaald: de schuldeiser, of een ander als een wettelijk voorschrift dat
bepaalt. -/
@[artikel "4:89" 4]
def art4_89_lid4_ontvanger {Partij : Type} (schuldeiser : Partij) (bijVoorschrift : Option Partij) : Partij :=
  bijVoorschrift.getD schuldeiser

/-- Art. 4:90 lid 2: bij contante betaling hoort een kwitantie. -/
@[artikel "4:90" 2]
def art4_90_lid2_kwitantieNodig (contant andersBepaald : Bool) : Bool := contant && !andersBepaald

/-- Art. 4:91: wat de schuldenaar kwijt is en wat de schuldeiser ontvangt bij betalingskosten `kosten`. Zij komen voor
de schuldenaar; alleen bij betaling door een bestuursorgaan aan iemand buiten de Europese Unie mogen zij van het bedrag
af. -/
@[artikel "4:91" 1, artikel "4:91" 2]
def art4_91_betaaldEnOntvangen (s : Schuldenaar) (schuldeiserBuitenEU andersBepaald inMindering : Bool)
    (bedrag kosten : Nat) : Nat × Nat :=
  if s == .bestuursorgaan && schuldeiserBuitenEU && !andersBepaald && inMindering
  then (bedrag - kosten + kosten, bedrag - kosten) else (bedrag + kosten, bedrag)

/-- Een openstaande schuld, uitgesplitst voor de toerekening (art. 4:92 lid 1). -/
structure Schuldstand where
  kosten : Nat
  verschenenRente : Nat
  /-- Hoofdsom en lopende rente. -/
  hoofdsomEnLopendeRente : Nat
  deriving DecidableEq, Repr

def Schuldstand.totaal (s : Schuldstand) : Nat := s.kosten + s.verschenenRente + s.hoofdsomEnLopendeRente

/-- Art. 4:92 lid 1: een betaling gaat eerst af van de kosten, dan van de verschenen rente en pas daarna van de
hoofdsom en de lopende rente. -/
@[artikel "4:92" 1]
def Schuldstand.na (s : Schuldstand) (betaald : Nat) : Schuldstand :=
  let r1 := betaald - s.kosten
  let r2 := r1 - s.verschenenRente
  ⟨s.kosten - betaald, s.verschenenRente - r1, s.hoofdsomEnLopendeRente - r2⟩

/-- De toerekening verdeelt de betaling alleen: het totaal daalt met precies het betaalde bedrag. -/
theorem art4_92_lid1_totaal (s : Schuldstand) (b : Nat) : (s.na b).totaal = s.totaal - b := by
  simp only [Schuldstand.na, Schuldstand.totaal]; omega

/-- Wie € 100 betaalt op € 20 kosten, € 5 rente en € 100 hoofdsom, houdt € 25 hoofdsom over. -/
example : (Schuldstand.mk 20 5 100).na 100 = ⟨0, 0, 25⟩ := by decide

/-- Art. 4:92 lid 2: bij meer schulden aan dezelfde schuldeiser kiest de schuldenaar bij de betaling welke hij voldoet.
Zegt hij niets, dan geeft dit artikel geen antwoord. -/
@[artikel "4:92" 2]
def art4_92_lid2_toegerekendAan {Schuld : Type} (aangewezen : Option Schuld) : Option Schuld := aangewezen

/-- Een verrekening (art. 4:93). -/
@[artikel "4:93"]
structure Art4_93_Verrekening where
  /-- Lid 1: een wettelijk voorschrift geeft de bevoegdheid. -/
  bijVoorschrift : Bool
  /-- Lid 2: de vordering en het bedrag zijn vermeld. -/
  vorderingEnBedragVermeld : Bool
  /-- Lid 4: beslag op de vordering van de schuldeiser zou nietig zijn (beslagvrij), in euro. -/
  beslagvrij : Nat := 0
  geldschuld : Nat
  vordering : Nat
  /-- Lid 5: er loopt uitstel van betaling. Dat houdt verrekening niet tegen. -/
  uitstel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:93: het bedrag dat de schuldenaar kan verrekenen. `geldschuld` is wat hij zelf moet betalen; het beslagvrije
deel daarvan blijft buiten schot. Lid 2 is gelezen als voorwaarde voor een geldige verrekening; een andere lezing ziet
een ontbrekende vermelding als een gebrek in de motivering. -/
@[artikel "4:93" 1, artikel "4:93" 2, artikel "4:93" 4, artikel "4:93" 5]
def Art4_93_Verrekening.bedrag (v : Art4_93_Verrekening) : Nat :=
  if v.bijVoorschrift && v.vorderingEnBedragVermeld then min (v.geldschuld - v.beslagvrij) v.vordering else 0

/-- Zonder grondslag in een wettelijk voorschrift wordt niet verrekend, anders dan in het gewone burgerlijk recht. -/
theorem art4_93_lid1_grondslag (v : Art4_93_Verrekening) (h : v.bijVoorschrift = false) : v.bedrag = 0 := by
  simp [Art4_93_Verrekening.bedrag, h]

/-- Art. 4:93 lid 3: tot welke dag de verrekening terugwerkt, "overeenkomstig artikel 129, eerste en tweede lid, van Boek 6 van het Burgerlijk Wetboek". `none`: er
valt niets te verrekenen. -/
@[artikel "4:93" 3]
def Art4_93_Verrekening.werktTerugTot (v : Art4_93_Verrekening) (bevoegdSinds : Dag) (renteBetaaldTot : Option Dag) : Option Dag :=
  if v.bedrag = 0 then none else some (BurgerlijkWetboek.art6_129_werktTerugTot bevoegdSinds renteBetaaldTot)

/-- **Verrekenen wist rente die nog openstaat, niet rente die al is betaald.** De verrekening gaat terug tot de dag waarop zij kon, en stopt bij de laatst betaalde
rente. -/
theorem art4_93_lid3_rente (v : Art4_93_Verrekening) (h : v.bedrag ≠ 0) (sinds rente : Dag) : v.werktTerugTot sinds none = some sinds ∧
    (sinds ≤ rente → v.werktTerugTot sinds (some rente) = some rente) := by
  refine ⟨by simp [Art4_93_Verrekening.werktTerugTot, h, BurgerlijkWetboek.art6_129_werktTerugTot], fun hr => ?_⟩
  simp [Art4_93_Verrekening.werktTerugTot, h, BurgerlijkWetboek.art6_129_werktTerugTot, Nat.max_eq_right hr]

/-- Art. 4:93 lid 5: uitstel van betaling maakt voor de verrekening geen verschil. -/
theorem art4_93_lid5_uitstel (v : Art4_93_Verrekening) (u : Bool) : { v with uitstel := u }.bedrag = v.bedrag := rfl

/-- Een beschikking tot uitstel van betaling (art. 4:94). -/
@[artikel "4:94"]
structure Uitstel where
  /-- Lid 3: de vermelde termijn: eerste en laatste dag. -/
  van : Dag
  tot : Dag
  /-- Lid 4: aan het uitstel zijn voorschriften verbonden. -/
  voorschriften : Bool := false
  deriving DecidableEq, Repr

@[artikel "4:94" 1, artikel "4:94" 3]
def Uitstel.geldtOp (u : Uitstel) (nu : Dag) : Bool := decide (u.van ≤ nu) && decide (nu ≤ u.tot)

/-- Art. 4:94 lid 2: tijdens het uitstel mag het bestuursorgaan niet aanmanen of invorderen. -/
@[artikel "4:94" 2]
def art4_94_lid2_magInvorderen (uitstel : List Uitstel) (nu : Dag) : Bool := !uitstel.any (·.geldtOp nu)

/-- Art. 4:94a: kwijtschelding kan als de nadelige gevolgen van invordering onevenredig zijn, tenzij een wettelijk
voorschrift anders bepaalt. -/
@[artikel "4:94a"]
def art4_94a_magKwijtschelden (andersBepaald onevenredig : Bool) : Bool := !andersBepaald && onevenredig

/-- Een voorschot (art. 4:95). -/
@[artikel "4:95"]
structure Voorschot where
  /-- Lid 1: redelijkerwijs is te verwachten dat een betalingsverplichting wordt vastgesteld. -/
  verplichtingTeVerwachten : Bool
  /-- Lid 1: een wettelijk voorschrift bepaalt anders. -/
  andersBepaald : Bool := false
  /-- Lid 2: het bedrag of de wijze waarop het wordt bepaald, is vermeld. -/
  bedragOfWijzeVermeld : Bool
  /-- Lid 3: een eigen betalingstermijn. -/
  eigenLaatsteDag : Option Dag := none
  /-- Lid 6: er zijn voorschriften aan verbonden. -/
  voorschriften : Bool := false
  deriving DecidableEq, Repr

@[artikel "4:95" 1, artikel "4:95" 2]
def Voorschot.toegestaan (v : Voorschot) : Bool :=
  v.verplichtingTeVerwachten && !v.andersBepaald && v.bedragOfWijzeVermeld

/-- Art. 4:95 lid 3: de laatste dag om het voorschot te betalen: de eigen termijn, of die van art. 4:87. -/
@[artikel "4:95" 3]
def Voorschot.laatsteDag (v : Voorschot) (bekendgemaakt : Dag) : Option Dag :=
  v.eigenLaatsteDag <|> art4_87_laatsteDag none ⟨bekendgemaakt, true, true, none⟩

/-- De afrekening na een voorschot. -/
@[artikel "4:95" 4]
structure Art4_95_Afrekening where
  nogTeBetalen : Nat
  terugTeVorderen : Nat
  deriving DecidableEq, Repr

/-- Art. 4:95 lid 4: voorschotten worden verrekend met de geldsom; wat te veel is betaald, kan worden teruggevorderd. -/
@[artikel "4:95" 4]
def art4_95_lid4_afrekening (geldsom voorschotten : Nat) : Art4_95_Afrekening :=
  ⟨geldsom - voorschotten, voorschotten - geldsom⟩

/-- Er wordt nooit tegelijk nabetaald en teruggevorderd. -/
theorem art4_95_lid4_eenVanBeide (g v : Nat) :
    (art4_95_lid4_afrekening g v).nogTeBetalen = 0 ∨ (art4_95_lid4_afrekening g v).terugTeVorderen = 0 := by
  simp only [art4_95_lid4_afrekening]; omega

/-- Art. 4:95 lid 5: een voorschot kan bij dwangbevel worden teruggehaald als dat ook voor de hoofdsom kan. -/
@[artikel "4:95" 5]
def art4_95_lid5_dwangbevel (dwangbevelVoorHoofdsom : Bool) : Bool := dwangbevelVoorHoofdsom

/-- Gronden om uitstel of een voorschot in te trekken of te wijzigen (art. 4:96 lid 1). -/
@[artikel "4:96" 1]
inductive Art4_96_Grond where
  /-- a -/
  | voorschriftenGeschonden
  /-- b: onjuiste of onvolledige gegevens; juiste zouden tot een andere beschikking hebben geleid. -/
  | onjuisteGegevens
  /-- c: veranderde omstandigheden verzetten zich tegen voortduring. -/
  | veranderdeOmstandigheden
  deriving DecidableEq, Repr

/-- Art. 4:96 lid 2: de betaling van een voorschot wordt alleen opgeschort bij een ernstig vermoeden van grond a of b.
Hoe lang dat duurt, staat in `art4_56_opgeschort` (`Subsidievaststelling.lean`); beide artikelen hebben dezelfde tekst.
-/
@[artikel "4:96" 2]
def Art4_96_Grond.schortBetalingOp : Art4_96_Grond → Bool
  | .voorschriftenGeschonden | .onjuisteGegevens => true
  | .veranderdeOmstandigheden => false

/-- Art. 4:94 lid 4 en 4:95 lid 6: aan uitstel van betaling en aan een voorschot kunnen voorschriften worden verbonden.
Zij gelden alleen als zij in de beschikking zelf staan. -/
@[artikel "4:94" 4, artikel "4:95" 6]
def voorschriftGeldt (inBeschikking : Bool) : Bool := inBeschikking

end Wetgeving.Awb
