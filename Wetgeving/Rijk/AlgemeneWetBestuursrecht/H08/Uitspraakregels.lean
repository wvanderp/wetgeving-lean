import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Mededeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraak
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Vooronderzoek
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek2.Dwangsom

/-!
# Awb, afdeling 8.2.6: uitspraak

Bron: BWBR0005537, toestand 2026-12-17. Art. 8:66–8:69a, 8:71–8:72a en 8:75–8:80. Art.
8:73 en 8:73a zijn vervallen; art. 8:70, 8:74 en de eerste zin van 8:75 staan in `Uitspraak.lean`.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-! ## Wanneer en hoe (art. 8:66–8:68) -/

/-- Art. 8:66 lid 1 en 2: de laatste dag voor een schriftelijke uitspraak: zes weken na de sluiting, in bijzondere
omstandigheden verlengd met ten hoogste zes weken. -/
@[artikel "8:66" 1, artikel "8:66" 2]
def art8_66_uiterlijk (onderzoekGesloten : Dag) (bijzondereOmstandigheden : Bool) (verlengingWeken : Nat := 0) :
    Option Dag :=
  AlgemeneTermijnenwet.einddag onderzoekGesloten
    (.weken (6 + if bijzondereOmstandigheden then min verlengingWeken 6 else 0))

/-- Onderzoek gesloten op 9 februari 2024: uitspraak uiterlijk op vrijdag 22 maart, na de langste verlenging op vrijdag
3 mei. -/
example : (art8_66_uiterlijk (Datum.nr ⟨2024, 2, 9⟩) false).map Kalender.datumVan = some ⟨2024, 3, 22⟩ ∧
    (art8_66_uiterlijk (Datum.nr ⟨2024, 2, 9⟩) true 10).map Kalender.datumVan = some ⟨2024, 5, 3⟩ := by
  set_option maxRecDepth 8000 in decide

/-- Art. 8:66 lid 3 en 8:68 lid 2: partijen horen van verlenging en van heropening. -/
@[artikel "8:66" 3, artikel "8:68" 2]
def partijenIngelicht (verlengdOfHeropend gemeld : Bool) : Bool := !verlengdOfHeropend || gemeld

/-- Een mondelinge uitspraak (art. 8:67). -/
@[artikel "8:67"]
structure MondelingeUitspraak where
  zittingGesloten : Dag
  gedaan : Dag
  /-- Lid 1: bij verdaging is het tijdstip aan partijen aangezegd. -/
  tijdstipAangezegd : Bool := false
  /-- Lid 2. -/
  beslissingEnGronden : Bool
  /-- Lid 5: uitgesproken in het openbaar, met de griffier erbij. -/
  openbaarMetGriffier : Bool
  /-- Lid 5: de vermelding van het rechtsmiddel. -/
  rechtsmiddel : Rechtsmiddelverwijzing
  /-- Lid 3, 4 en 6: het proces-verbaal, waarin ook het rechtsmiddel staat. -/
  procesVerbaal : ProcesVerbaal
  rechtsmiddelInProcesVerbaal : Bool
  deriving DecidableEq, Repr

/-- Art. 8:67 lid 1: onmiddellijk na de sluiting van de zitting, of ten hoogste een week later als dat is aangezegd. -/
@[artikel "8:67" 1]
def MondelingeUitspraak.opTijd (m : MondelingeUitspraak) : Bool :=
  m.gedaan == m.zittingGesloten ||
    (m.tijdstipAangezegd && decide (m.zittingGesloten < m.gedaan) && decide (m.gedaan ≤ m.zittingGesloten + weken 1))

/-- Art. 8:67: de mondelinge uitspraak voldoet. -/
@[artikel "8:67" 1, artikel "8:67" 2, artikel "8:67" 3, artikel "8:67" 4, artikel "8:67" 5, artikel "8:67" 6]
def MondelingeUitspraak.inOrde (m : MondelingeUitspraak) : Bool :=
  m.opTijd && m.beslissingEnGronden && m.openbaarMetGriffier && m.rechtsmiddel.volledig && m.procesVerbaal.inOrde &&
    m.rechtsmiddelInProcesVerbaal

/-- Art. 8:68 lid 1: heropenen kan als het onderzoek naar het oordeel van de rechter niet volledig was; hij bepaalt dan
hoe het verdergaat. -/
@[artikel "8:68" 1]
def art8_68_kanHeropenen (nietVolledig vervolgBepaald : Bool) : Bool := nietVolledig && vervolgBepaald

/-! ## Waarover de rechter oordeelt (art. 8:69 en 8:69a) -/

/-- Waarop de rechter zijn oordeel wil baseren (art. 8:69). -/
@[artikel "8:69"]
inductive Uitspraakgrondslag where
  /-- Lid 1: beroepschrift, overgelegde stukken, vooronderzoek of zitting. -/
  | dossier
  /-- Lid 2: een rechtsgrond die niemand noemde bij een aangevoerd punt. -/
  | rechtsgrondBijAangevoerdPunt
  /-- Lid 3: feiten die partijen niet aanvoerden. -/
  | feitAmbtshalve
  /-- Iets waarover het beroep niet gaat en dat ook niet in de stukken staat. -/
  | buitenHetGeschil
  deriving DecidableEq, Repr

/-- Hoe de rechter met een grondslag omgaat. -/
inductive Aanvulling where
  | moet | kan | magNiet
  deriving DecidableEq, Repr

/-- Art. 8:69 lid 1–3: rechtsgronden vult de rechter altijd aan ("vult … aan"), feiten als hij dat wil ("kan"). Buiten
de grondslag van lid 1 oordeelt hij niet. -/
@[artikel "8:69" 1, artikel "8:69" 2, artikel "8:69" 3]
def Uitspraakgrondslag.aanvulling : Uitspraakgrondslag → Aanvulling
  | .dossier | .rechtsgrondBijAangevoerdPunt => .moet
  | .feitAmbtshalve => .kan
  | .buitenHetGeschil => .magNiet

/-- Een beroepsgrond: een regel die geschonden zou zijn (art. 8:69a). -/
@[artikel "8:69a"]
structure Beroepsgrond where
  /-- Het besluit is in strijd met deze geschreven of ongeschreven regel of dit algemene rechtsbeginsel. -/
  strijd : Bool
  /-- De regel strekt kennelijk niet tot bescherming van de belangen van wie zich erop beroept (oordeel). -/
  kennelijkNietBeschermend : Bool
  /-- Art. 6:22: aannemelijk is dat belanghebbenden niet zijn benadeeld. -/
  gebrekGepasseerd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:69a en 6:22: deze grond kan tot vernietiging leiden. -/
@[artikel "8:69a", artikel "6:22"]
def Beroepsgrond.vernietigt (g : Beroepsgrond) : Bool := g.strijd && !g.kennelijkNietBeschermend && !g.gebrekGepasseerd

/-- Art. 8:69a: een concurrent die zich beroept op een regel die alleen omwonenden beschermt, krijgt op die grond geen
vernietiging, ook al is de regel geschonden. -/
example : ({ strijd := true, kennelijkNietBeschermend := true } : Beroepsgrond).vernietigt = false := by decide

/-- Art. 8:71: is alleen de burgerlijke rechter bevoegd, dan vermeldt de uitspraak dat. De burgerlijke rechter is
daaraan gebonden, dus kan zich niet op grond van de bevoegdheid van de bestuursrechter onbevoegd verklaren. -/
@[artikel "8:71"]
def art8_71_burgerlijkeRechterGebonden (alleenBurgerlijkeRechter vermeldInUitspraak : Bool) : Bool :=
  alleenBurgerlijkeRechter && vermeldInUitspraak

/-! ## Gegrond beroep (art. 8:72 en 8:72a) -/

/-- Wat de rechter na de vernietiging bepaalt (art. 8:72 lid 3 en 4). -/
@[artikel "8:72" 3, artikel "8:72" 4]
inductive NaVernietiging where
  /-- Lid 3 onder a: de rechtsgevolgen blijven (deels) in stand. -/
  | rechtsgevolgenInStand
  /-- Lid 3 onder b: de uitspraak komt in de plaats van het besluit. -/
  | zelfInDeZaakVoorzien
  /-- Lid 4: opdracht voor een nieuw besluit. `zonderVoorbereiding`: voorschriften daarover blijven buiten toepassing
  (a). `termijn`: dagen die het bestuursorgaan krijgt (b). -/
  | opdracht (zonderVoorbereiding : Bool) (termijn : Option Nat)
  /-- Alleen vernietiging. -/
  | niets
  deriving DecidableEq, Repr

/-- Een uitspraak op een beroep (art. 8:70, 8:72 en 8:72a). -/
@[artikel "8:72"]
structure Dictum where
  uitspraak : Uitspraaksoort
  /-- Lid 1: het besluit is geheel of gedeeltelijk vernietigd. -/
  vernietigd : Bool
  daarna : NaVernietiging := .niets
  /-- Lid 4: toepassing van lid 3 is niet mogelijk (oordeel). -/
  lid3NietMogelijk : Bool := false
  /-- Lid 6: een dwangsom voor als het bestuursorgaan de uitspraak niet naleeft, in een van de vormen van art. 611b Rv. -/
  dwangsom : Option WetboekVanBurgerlijkeRechtsvordering.Dwangsomvorm := none
  /-- Art. 8:72a: het vernietigde besluit legt een bestuurlijke boete op. -/
  boetebeschikking : Bool := false
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "611a" voor Dictum omdat "art. 8:72 lid 6: de dwangsom"

/-- Art. 8:72 lid 1, 3 en 4 en 8:72a: deze uitspraak is mogelijk. Gegrond en vernietigen horen bij elkaar. Een opdracht
kan alleen als lid 3 niet mogelijk is. Bij een boete moet de rechter zelf in de zaak voorzien. -/
@[artikel "8:72" 1, artikel "8:72" 3, artikel "8:72" 4, artikel "8:72a"]
def Dictum.mogelijk (d : Dictum) : Bool :=
  (d.uitspraak == .gegrond) == d.vernietigd && (d.vernietigd || d.daarna == .niets) &&
    (match d.daarna with | .opdracht _ _ => d.lid3NietMogelijk | _ => true) &&
    (!(d.vernietigd && d.boetebeschikking) || d.daarna == .zelfInDeZaakVoorzien)

/-- Art. 8:72 lid 2 en 3 onder a: welke rechtsgevolgen gelden na de uitspraak? `none`: geen. -/
@[artikel "8:72" 2, artikel "8:72" 3]
def Dictum.rechtsgevolgen {G : Type} (d : Dictum) (oud inPlaats : G) : Option G :=
  if !d.vernietigd then some oud
  else match d.daarna with
    | .rechtsgevolgenInStand => some oud
    | .zelfInDeZaakVoorzien => some inPlaats
    | .opdracht _ _ | .niets => none

/-- Een kale vernietiging neemt ook de rechtsgevolgen weg. -/
theorem Dictum.kaleVernietiging {G : Type} (d : Dictum) (o p : G) (h : d.vernietigd = true) (hd : d.daarna = .niets) :
    d.rechtsgevolgen o p = none := by simp [Dictum.rechtsgevolgen, h, hd]

/-- Bij een vernietigde boete kan de rechter de zaak dus niet teruggeven aan het bestuursorgaan. -/
theorem Dictum.boeteNietTerug (d : Dictum) (h : d.boetebeschikking = true) (v : d.vernietigd = true) (z : Bool)
    (t : Option Nat) (hd : d.daarna = .opdracht z t) : d.mogelijk = false := by
  cases d; subst h v hd; simp [Dictum.mogelijk]

/-- Art. 8:72 lid 5: de rechter kan bij zijn uitspraak een voorlopige voorziening treffen, maar moet zeggen wanneer die
vervalt. -/
@[artikel "8:72" 5]
def art8_72_lid5_inOrde (voorzieningNodig tijdstipVervalBepaald : Bool) : Bool :=
  voorzieningNodig && tijdstipVervalBepaald

/-- Art. 8:72 lid 6: verbeurde dwangsommen, in euro, na zoveel dagen of keren dat het bestuursorgaan niet voldoet (art. 611b Rv). Zij gaan naar
de partij die de rechter aanwijst. -/
@[artikel "8:72" 6]
def Dictum.verbeurd (d : Dictum) (keren : Nat) : Nat := d.dwangsom.elim 0 (·.verbeurd keren)

/-- Art. 8:72 lid 6 en art. 611d Rv: kan de rechter de dwangsom die op deze dag is verbeurd nog opheffen of verminderen? Alleen als het
bestuursorgaan de uitspraak toen al niet kon naleven. -/
@[artikel "8:72" 6]
def Dictum.dwangsomHerzienbaar (d : Dictum) (onmogelijkVanaf : Option Dag) (verbeurdOp : Dag) : Bool :=
  d.dwangsom.isSome && WetboekVanBurgerlijkeRechtsvordering.art611d_herzienbaar onmogelijkVanaf verbeurdOp

/-- **Een bestuursorgaan dat de uitspraak wel kan naleven, komt niet van de dwangsom af.** -/
theorem Dictum.herzienAlleenBijOnmacht (d : Dictum) (v : Dag) : d.dwangsomHerzienbaar none v = false := by
  simp [Dictum.dwangsomHerzienbaar, WetboekVanBurgerlijkeRechtsvordering.art611d_herzienbaar]

/-- Een dictum zonder dwangsom kost nooit iets, hoe lang het bestuursorgaan ook wacht; met een maximum blijft het daaronder. -/
theorem Dictum.verbeurd_grens (d : Dictum) (b m k : Nat) (h : d.dwangsom = none ∨ d.dwangsom = some (.perTijdseenheid b (some m))) :
    d.verbeurd k ≤ m := by
  rcases h with h | h
  · simp [Dictum.verbeurd, h]
  · simpa [Dictum.verbeurd, h] using (WetboekVanBurgerlijkeRechtsvordering.art611b_maximum b m k).1

/-! ## Proceskosten (art. 8:75 en 8:75a) -/

/-- Wie in de kosten wordt veroordeeld (art. 8:75 lid 1). -/
@[artikel "8:75" 1]
inductive Kostenveroordeelde where
  | bestuursorgaan
  /-- `kennelijkOnredelijk`: hij maakte kennelijk onredelijk gebruik van procesrecht (oordeel). -/
  | natuurlijkPersoon (kennelijkOnredelijk : Bool)
  | andereRechtspersoon
  deriving DecidableEq, Repr

/-- Art. 8:75 lid 1, derde zin: een burger betaalt alleen bij kennelijk onredelijk gebruik van procesrecht. Voor een bv
geldt die bescherming naar de letter niet. -/
@[artikel "8:75" 1]
def Kostenveroordeelde.kan : Kostenveroordeelde → Bool
  | .bestuursorgaan | .andereRechtspersoon => true
  | .natuurlijkPersoon k => k

/-- Art. 8:75 lid 1, tweede zin: kosten van het bezwaar alleen volgens art. 7:15 lid 2–4, dus alleen als daarom op tijd
is gevraagd en het besluit wegens een verwijtbare onrechtmatigheid is herroepen. Over kosten van administratief beroep,
zie `art7_28_vergoeden`. -/
@[artikel "8:75" 1]
def art8_75_bezwaarkosten (verzoekVoorBeslissing redelijkerwijs herroepen teWijten : Bool) : Bool :=
  art7_15_vergoeden verzoekVoorBeslissing redelijkerwijs herroepen teWijten

/-- Art. 8:75 lid 2: met een toevoeging gaat het bedrag naar de rechtsbijstandverlener, zoals in bezwaar. -/
@[artikel "8:75" 2]
def art8_75_lid2_betalenAan (toevoeging : Bool) : Vergoedingsontvanger := art7_15_lid5_betalenAan toevoeging

/-- Een verzoek om proceskosten na intrekking van het beroep (art. 8:75a). -/
@[artikel "8:75a"]
structure Kostenverzoek where
  /-- Het beroep is ingetrokken omdat het bestuursorgaan geheel of gedeeltelijk tegemoetkwam. -/
  wegensTegemoetkoming : Bool
  /-- Lid 1: het verzoek is tegelijk met de intrekking gedaan. -/
  tegelijkMetIntrekking : Bool
  /-- Lid 2: het bestuursorgaan kon verweer voeren. -/
  verweerMogelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 8:75a lid 1: later vragen maakt het verzoek niet-ontvankelijk. -/
@[artikel "8:75a" 1]
def Kostenverzoek.ontvankelijk (k : Kostenverzoek) : Bool := k.tegelijkMetIntrekking

/-- Art. 8:75a lid 1 en 2: het bestuursorgaan kan bij afzonderlijke uitspraak in de kosten worden veroordeeld. -/
@[artikel "8:75a" 1, artikel "8:75a" 2]
def Kostenverzoek.kanVeroordelen (k : Kostenverzoek) : Bool :=
  k.ontvankelijk && k.wegensTegemoetkoming && k.verweerMogelijk

/-- Art. 8:75a lid 3: is alles mondeling gegaan, dan sluit de rechter het onderzoek; anders gelden afdeling 8.2.4 en
8.2.5, met de mogelijkheid van een uitspraak zonder zitting. -/
@[artikel "8:75a" 3]
def art8_75a_lid3_sluitMeteen (toelichtingMondeling verweerMondeling : Bool) : Bool :=
  toelichtingMondeling && verweerMondeling

/-! ## De tekst van de uitspraak en wat ermee gebeurt (art. 8:76–8:80) -/

/-- Een betaling waartoe een uitspraak kan verplichten. -/
@[artikel "8:76"]
inductive Uitspraakbetaling where
  | griffierecht (artikel_ : String)
  | proceskosten
  | schade
  | dwangsom
  | geldsom
  deriving DecidableEq, Repr

/-- Art. 8:76: griffierecht (art. 8:74, 8:82 lid 4 en 8:87 lid 3), proceskosten (8:75 en 8:75a) en schade (8:95) kunnen
met de uitspraak zelf worden geïnd. Art. 8:82 lid 5, 8:109 en 8:114 staan niet in de lijst; in hoger beroep geldt de
bepaling overeenkomstig (art. 8:108). -/
@[artikel "8:76"]
def Uitspraakbetaling.executorialeTitel : Uitspraakbetaling → Bool
  | .griffierecht a => ["8:74", "8:82 lid 4", "8:87 lid 3"].contains a
  | .proceskosten | .schade => true
  | .dwangsom | .geldsom => false

vereist WetboekVanBurgerlijkeRechtsvordering art "430" voor Uitspraakbetaling.executorialeTitel omdat "de tenuitvoerlegging"

/-- De schriftelijke uitspraak (art. 8:77). -/
@[artikel "8:77"]
structure SchriftelijkeUitspraak where
  namenPartijen : Bool
  gronden : Bool
  beslissing : Bool
  namenRechters : Bool
  dag : Bool
  rechtsmiddel : Rechtsmiddelverwijzing
  /-- Lid 2: welke regel of welk beginsel geschonden is. -/
  geschondenRegel : Bool := false
  ondertekendVoorzitter : Bool
  ondertekendGriffier : Bool
  verhinderingVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:77: de tekst voldoet. Alleen bij een gegrond beroep moet de geschonden regel worden genoemd. -/
@[artikel "8:77" 1, artikel "8:77" 2, artikel "8:77" 3]
def SchriftelijkeUitspraak.inOrde (s : SchriftelijkeUitspraak) (u : Uitspraaksoort) : Bool :=
  s.namenPartijen && s.gronden && s.beslissing && s.namenRechters && s.dag && s.rechtsmiddel.volledig &&
    (u != .gegrond || s.geschondenRegel) &&
    ((s.ondertekendVoorzitter && s.ondertekendGriffier) || s.verhinderingVermeld)

/-- Art. 8:78: de uitspraak is openbaar, ook als de deuren op de zitting gesloten waren. -/
@[artikel "8:78"]
def art8_78_openbaar (_zittingGesloten : Bool) : Bool := true

/-- Art. 8:79 lid 1: de laatste dag waarop partijen kosteloos een afschrift krijgen: twee weken na de dagtekening. -/
@[artikel "8:79" 1]
def art8_79_lid1_uiterlijk (dagtekening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekening (.weken 2)

/-- Wie een afschrift van de uitspraak vraagt of krijgt (art. 8:79). -/
@[artikel "8:79"]
inductive Afschriftontvanger where
  | partij
  | ander
  /-- Lid 3: in zaken over art. 101 of 102 VWEU, onverwijld. -/
  | europeseCommissie
  deriving DecidableEq, Repr

/-- Art. 8:79 lid 1–3: alleen anderen dan partijen en de Commissie betalen. -/
@[artikel "8:79" 1, artikel "8:79" 2, artikel "8:79" 3]
def Afschriftontvanger.betaalt : Afschriftontvanger → Bool
  | .ander => true
  | .partij | .europeseCommissie => false

vereist WetTarievenInStrafzaken voor Afschriftontvanger.betaalt omdat "lid 2: de kosten van een afschrift"

/-- Art. 8:79 lid 3: de verstrekking loopt via de Raad voor de rechtspraak, behalve bij de Hoge Raad en de Afdeling
bestuursrechtspraak. -/
@[artikel "8:79" 3]
def art8_79_lid3_viaRaadVoorDeRechtspraak (r : Bestuursrechter) : Bool :=
  r != .hogeRaad && r != .afdelingBestuursrechtspraak

/-- Art. 8:80: de vernietiging wordt meegedeeld zoals het besluit bekend moest worden gemaakt, als het besluit niet tot
belanghebbenden was gericht of de uitspraak ervoor in de plaats kwam. -/
@[artikel "8:80" 1, artikel "8:80" 2]
def Dictum.mededelen (d : Dictum) (gerichtTotBelanghebbenden : Bool) : Bool :=
  d.vernietigd && (!gerichtTotBelanghebbenden || d.daarna == .zelfInDeZaakVoorzien)

end Wetgeving.Awb
