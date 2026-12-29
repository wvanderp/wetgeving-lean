import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Mededinging
import Basis.Verwijzing

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 149–161a: wanneer staat een feit vast?

Bron: BWBR0001827, toestand 2026-07-14.
<https://wetten.overheid.nl/BWBR0001827/2026-07-14>

`Stelling.staatVast` zegt of de rechter van een feit mag uitgaan. `Bewijskracht` zegt wat een bewijsmiddel daarvoor waard is, en
`Akte.kracht` hoeveel dat bij een akte is. Of de rechter overtuigd is en of tegenbewijs slaagt, is een oordeel en dus invoer.
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-! ## Feiten en bewijslast (art. 149 en 150) -/

/-- Een feit of recht in een geding (art. 149). -/
@[artikel "149" 1, artikel "149" 2]
structure Stelling where
  /-- Gesteld, of in het geding aan de rechter ter kennis gekomen. -/
  inGeding : Bool
  /-- Lid 2: van algemene bekendheid, of een algemene ervaringsregel. -/
  algemeenBekend : Bool := false
  /-- De wederpartij betwist het voldoende. -/
  voldoendeBetwist : Bool
  /-- Aanvaarding zou leiden tot een rechtsgevolg dat niet ter vrije bepaling van partijen staat. -/
  nietVrijBepaalbaar : Bool := false
  /-- De rechter verlangt in dat geval toch bewijs. -/
  bewijsVerlangd : Bool := false
  bewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 149: mag de rechter van dit feit uitgaan? Wat niet voldoende is betwist, moet hij als vaststaand beschouwen, tenzij hij bewijs mag
verlangen en dat ook doet. -/
@[artikel "149" 1, artikel "149" 2]
def Stelling.staatVast (s : Stelling) : Bool :=
  s.algemeenBekend || (s.inGeding && (s.bewezen || (!s.voldoendeBetwist && !(s.nietVrijBepaalbaar && s.bewijsVerlangd))))

/-- **Wie zwijgt, geeft toe**, zolang partijen over het gevolg zelf mogen beslissen. De rechter kan dan ook geen bewijs verlangen. -/
theorem art149_zwijgen (s : Stelling) (h : s.inGeding = true) (hb : s.voldoendeBetwist = false) (hv : s.nietVrijBepaalbaar = false) :
    s.staatVast = true := by simp [Stelling.staatVast, h, hb, hv]

/-- Een bewezen feit dat niemand in het geding bracht, telt niet, tenzij iedereen het weet. -/
theorem art149_buitenGeding (s : Stelling) (h : s.inGeding = false) : s.staatVast = s.algemeenBekend := by simp [Stelling.staatVast, h]

/-- De twee kanten van een geding. -/
inductive Procespartij where
  | eiser | gedaagde
  deriving DecidableEq, Repr

/-- Art. 150: de bewijslast ligt bij wie zich op het rechtsgevolg beroept. `andereVerdeling`: wat een bijzondere regel of de redelijkheid en
billijkheid (oordeel) anders bepaalt. -/
@[artikel "150"]
def art150_bewijslast (beroeptZich : Procespartij) (andereVerdeling : Option Procespartij := none) : Procespartij :=
  andereVerdeling.getD beroeptZich

/-- Art. 150: kan de rechter het rechtsgevolg aannemen? Blijft het feit onzeker, dan verliest wie de bewijslast draagt. -/
@[artikel "150"]
def art150_wintOpDitPunt (s : Stelling) (bewijslast beroeptZich : Procespartij) : Bool :=
  if bewijslast = beroeptZich then s.staatVast else true

/-- **Bij twijfel verliest wie iets beweert.** Een betwist en onbewezen feit helpt de partij die zich erop beroept alleen als de bewijslast is
omgekeerd. -/
theorem art150_twijfel (p : Procespartij) (anders : Option Procespartij) (s : Stelling) (hb : s.voldoendeBetwist = true)
    (hn : s.bewezen = false) (ha : s.algemeenBekend = false) :
    art150_wintOpDitPunt s (art150_bewijslast p anders) p = true ↔ ∃ q, anders = some q ∧ q ≠ p := by
  cases anders <;> simp [art150_wintOpDitPunt, art150_bewijslast, Stelling.staatVast, hb, hn, ha]

/-! ## Bewijskracht (art. 151 en 152) -/

/-- Wat een bewijsmiddel waard is. -/
@[artikel "151" 1, artikel "152" 2]
inductive Bewijskracht where
  /-- Het levert geen bewijs op (art. 159 lid 2). -/
  | geen
  /-- Art. 152 lid 2: de rechter waardeert het zelf. -/
  | vrij
  /-- Art. 151 lid 1: de rechter moet het voor waar houden, tot tegenbewijs is geleverd. -/
  | dwingend
  /-- De wet sluit tegenbewijs uit (art. 151 lid 2, slot; art. 161a). -/
  | onweerlegbaar
  deriving DecidableEq, Repr

/-- Art. 151 en 152 lid 2: neemt de rechter het feit aan op grond van dit bewijsmiddel? `overtuigd` en `tegenbewijs` zijn oordelen. -/
@[artikel "151" 1, artikel "151" 2, artikel "152" 2]
def Bewijskracht.aangenomen (overtuigd tegenbewijs : Bool) : Bewijskracht → Bool
  | .geen => false
  | .vrij => overtuigd
  | .dwingend => !tegenbewijs
  | .onweerlegbaar => true

/-- **Alleen bij dwingend bewijs moet de rechter iets aannemen dat hij zelf niet gelooft, tot het is weerlegd.** Bij onweerlegbaar bewijs helpt
ook dat niet meer. -/
theorem art151_tegenZijnOvertuiging (k : Bewijskracht) :
    (k.aangenomen false false = true ∧ k.aangenomen false true = false) ↔ k = .dwingend := by cases k <;> decide

/-! ## Akten (art. 156–160) -/

/-- Een ondertekend of ander geschrift (art. 156). -/
@[artikel "156" 1, artikel "156" 2]
structure Geschrift where
  ondertekend : Bool
  /-- "bestemd om tot bewijs te dienen" -/
  bestemdTotBewijs : Bool
  /-- Lid 2: in de vereiste vorm. -/
  vereisteVorm : Bool := false
  /-- Lid 2: bevoegd opgemaakt door een ambtenaar, of door een ander aan wie de wet het opdraagt. -/
  bevoegdOpgemaakt : Bool := false
  deriving DecidableEq, Repr

@[artikel "156" 2, artikel "156" 3]
inductive Aktesoort where
  | authentiek | onderhands
  deriving DecidableEq, Repr

/-- Art. 156: wat voor akte is dit? `none`: geen akte. -/
@[artikel "156" 1, artikel "156" 2, artikel "156" 3]
def Geschrift.akte (g : Geschrift) : Option Aktesoort :=
  if g.ondertekend && g.bestemdTotBewijs then some (if g.vereisteVorm && g.bevoegdOpgemaakt then .authentiek else .onderhands) else none

/-- **Een vormfout bij de notaris maakt de akte niet waardeloos**: zij is dan nog een onderhandse akte. -/
theorem art156_vormfout (g : Geschrift) (h : g.akte = some .authentiek) : { g with vereisteVorm := false }.akte = some .onderhands := by
  obtain ⟨a, b, c, d⟩ := g
  cases a <;> cases b <;> simp_all [Geschrift.akte]

/-- Wat er in de akte staat (art. 157). -/
@[artikel "157" 1, artikel "157" 2]
inductive Aktedeel where
  /-- Lid 1: wat de ambtenaar binnen zijn bevoegdheid zelf waarnam of deed. -/
  | waarnemingAmbtenaar
  /-- Lid 2: de verklaring van een partij over wat de akte voor de wederpartij moet bewijzen. `vrijeBepaling`: het gevolg staat ter vrije
  bepaling van partijen. -/
  | partijverklaring (vrijeBepaling : Bool)
  | overig
  deriving DecidableEq, Repr

/-- Tegenover wie de akte wordt gebruikt (art. 157). -/
@[artikel "157" 1, artikel "157" 2]
inductive Tegenover where
  | partij
  /-- Lid 2: wie het recht van een partij verkreeg, onder algemene of bijzondere titel. -/
  | rechtverkrijgende (naDeAkte : Bool)
  | derde
  deriving DecidableEq, Repr

/-- Art. 157 lid 2: telt hij als partij? -/
@[artikel "157" 2]
def Tegenover.alsPartij : Tegenover → Bool
  | .partij => true
  | .rechtverkrijgende na => na
  | .derde => false

/-- Een belofte in een onderhandse akte (art. 158). -/
@[artikel "158" 1, artikel "158" 2]
structure Eenzijdigebelofte where
  /-- Lid 1: alleen deze partij gaat verbintenissen aan, en die strekken tot betaling van een geldsom. -/
  eenPartijGeldsom : Bool
  geheelHandgeschreven : Bool := false
  /-- Een goedkeuring met de geldsom voluit in letters. -/
  goedkeuringVoluit : Bool := false
  obligatielening : Bool := false
  /-- De schuldenaar handelde in beroep of bedrijf. -/
  beroepOfBedrijf : Bool := false
  deriving DecidableEq, Repr

/-- Art. 158: de akte mist de dwingende kracht van art. 157 lid 2. -/
@[artikel "158" 1, artikel "158" 2]
def Eenzijdigebelofte.zwak (b : Eenzijdigebelofte) : Bool :=
  b.eenPartijGeldsom && !(b.geheelHandgeschreven || b.goedkeuringVoluit) && !(b.obligatielening || b.beroepOfBedrijf)

/-- Art. 157 en 158: hoeveel bewijst dit deel van de akte tegenover deze persoon? Art. 158 geldt alleen voor onderhandse akten. -/
@[artikel "157" 1, artikel "157" 2, artikel "158" 1]
def Aktesoort.kracht (s : Aktesoort) (deel : Aktedeel) (t : Tegenover) (b : Eenzijdigebelofte := ⟨false, false, false, false, false⟩) :
    Bewijskracht :=
  match deel with
  | .waarnemingAmbtenaar => if s = .authentiek then .dwingend else .vrij
  | .partijverklaring vrije => if t.alsPartij && vrije && !(s == .onderhands && b.zwak) then .dwingend else .vrij
  | .overig => .vrij

/-- **De notaris bewijst dat iets is gezegd, niet dat het waar is.** Tegenover een derde levert alleen de eigen waarneming van de ambtenaar
dwingend bewijs op. -/
theorem art157_derde (s : Aktesoort) (d : Aktedeel) (b : Eenzijdigebelofte) :
    s.kracht d .derde b = .dwingend ↔ s = .authentiek ∧ d = .waarnemingAmbtenaar := by
  cases s <;> cases d <;> simp [Aktesoort.kracht, Tegenover.alsPartij]

/-- **Een getypte schuldbekentenis van een particulier bindt de rechter niet; bij de notaris wel.** Heeft de schuldenaar het bedrag voluit in
letters goedgekeurd, dan bindt ook de onderhandse akte. -/
theorem art158_schuldbekentenis :
    Aktesoort.onderhands.kracht (.partijverklaring true) .partij { eenPartijGeldsom := true } = .vrij ∧
    Aktesoort.authentiek.kracht (.partijverklaring true) .partij { eenPartijGeldsom := true } = .dwingend ∧
    Aktesoort.onderhands.kracht (.partijverklaring true) .partij { eenPartijGeldsom := true, goedkeuringVoluit := true } = .dwingend := by
  decide

/-- **Wie het recht al had voordat de akte werd gemaakt, is er niet dwingend aan gebonden**; wie het daarna kreeg wel. -/
theorem art157_rechtverkrijgende (s : Aktesoort) :
    s.kracht (.partijverklaring true) (.rechtverkrijgende false) = .vrij ∧ s.kracht (.partijverklaring true) (.rechtverkrijgende true) = .dwingend := by
  cases s <;> decide

/-- Ook een aandeel in een obligatielening bindt zonder handgeschreven bedrag. -/
theorem art158_obligatie (b : Eenzijdigebelofte) (h : b.obligatielening = true) :
    Aktesoort.onderhands.kracht (.partijverklaring true) .partij b = .dwingend := by
  simp [Aktesoort.kracht, Tegenover.alsPartij, Eenzijdigebelofte.zwak, h]

/-- Een ondernemer heeft die bescherming nooit. -/
theorem art158_ondernemer (b : Eenzijdigebelofte) (h : b.beroepOfBedrijf = true) :
    Aktesoort.onderhands.kracht (.partijverklaring true) .partij b = .dwingend := by
  simp [Aktesoort.kracht, Tegenover.alsPartij, Eenzijdigebelofte.zwak, h]

/-- Hoe de handtekening onder een onderhandse akte wordt bestreden (art. 159 lid 2). -/
@[artikel "159" 2]
structure Handtekeningverweer where
  /-- De akte wordt ingeroepen tegen de ondertekenaar zelf, niet tegen bijvoorbeeld zijn erfgenaam. -/
  tegenOndertekenaar : Bool
  stelligOntkend : Bool := false
  /-- Alleen verklaard de echtheid niet te erkennen. -/
  nietErkend : Bool := false
  /-- Bewezen is van wie de ondertekening afkomstig is. -/
  herkomstBewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 159 lid 2: de akte levert voorlopig geen bewijs op. Een ander dan de ondertekenaar hoeft de echtheid alleen niet te erkennen. -/
@[artikel "159" 2]
def Handtekeningverweer.slaagt (v : Handtekeningverweer) : Bool :=
  (v.stelligOntkend || (!v.tegenOndertekenaar && v.nietErkend)) && !v.herkomstBewezen

/-- Art. 159 lid 2: de kracht van een onderhandse akte na dit verweer. -/
@[artikel "159" 2]
def Handtekeningverweer.kracht (v : Handtekeningverweer) (zonderVerweer : Bewijskracht) : Bewijskracht :=
  if v.slaagt then .geen else zonderVerweer

/-- **"Dat herken ik niet" is genoeg voor de erfgenaam, niet voor wie zelf zou hebben getekend.** -/
theorem art159_nietErkend (k : Bewijskracht) :
    Handtekeningverweer.kracht { tegenOndertekenaar := true, nietErkend := true } k = k ∧
    Handtekeningverweer.kracht { tegenOndertekenaar := false, nietErkend := true } k = .geen := ⟨rfl, rfl⟩

/-- Art. 159 lid 1: wat eruitziet als een authentieke akte geldt als zodanig, tot het tegendeel is bewezen. -/
@[artikel "159" 1]
def art159_lid1_soort (uiterlijkAuthentiek tegendeelBewezen : Bool) (werkelijk : Aktesoort) : Aktesoort :=
  if uiterlijkAuthentiek && !tegendeelBewezen then .authentiek else werkelijk

/-- **Wie een notariële akte vals noemt, moet dat bewijzen; wie een onderhandse akte betwist, legt het bewijs juist bij de ander.** -/
theorem art159_omgekeerd (d : Aktedeel) (t : Tegenover) :
    (art159_lid1_soort true false .onderhands).kracht d t = Aktesoort.authentiek.kracht d t ∧
    Handtekeningverweer.kracht { tegenOndertekenaar := true, stelligOntkend := true } (Aktesoort.onderhands.kracht d t) = .geen := ⟨rfl, rfl⟩

/-- Art. 160: een afschrift bewijst evenveel als het origineel als het een grosse of een geheel afschrift is van een authentieke akte die moet
worden bewaard, afgegeven door een bevoegde ambtenaar. Anders ligt de kracht alleen in de oorspronkelijke akte. -/
@[artikel "160" 1, artikel "160" 2]
def art160_krachtAfschrift (s : Aktesoort) (grosseOfGeheel moetBewaard bevoegdAfgegeven : Bool) (origineel : Bewijskracht) : Bewijskracht :=
  if s = .authentiek && grosseOfGeheel && moetBewaard && bevoegdAfgegeven then origineel else .vrij

/-- **Een kopie van een onderhandse akte bewijst nooit dwingend.** -/
theorem art160_kopieOnderhands (g m b : Bool) (k : Bewijskracht) : art160_krachtAfschrift .onderhands g m b k = .vrij := by
  simp [art160_krachtAfschrift]

/-! ## Uitspraken van anderen (art. 161 en 161a) -/

/-- Een strafvonnis in een civiele zaak (art. 161). -/
@[artikel "161"]
structure Strafvonnis where
  gewijsde : Bool
  opTegenspraak : Bool
  nederlandseStrafrechter : Bool
  bewezenverklaard : Bool
  deriving DecidableEq, Repr

/-- Art. 161: dwingend bewijs dat de veroordeelde het feit beging. -/
@[artikel "161"]
def Strafvonnis.kracht (v : Strafvonnis) : Bewijskracht :=
  if v.gewijsde && v.opTegenspraak && v.nederlandseStrafrechter && v.bewezenverklaard then .dwingend else .vrij

/-- **Een vrijspraak bindt de civiele rechter niet.** Het slachtoffer kan het feit dan nog steeds bewijzen. -/
theorem art161_vrijspraak (v : Strafvonnis) (h : v.bewezenverklaard = false) : v.kracht = .vrij := by simp [Strafvonnis.kracht, h]

/-- **Dwingend is het strafvonnis alleen als alles klopt**: ook een verstekvonnis, een vonnis waartegen nog beroep loopt of een buitenlands vonnis is
gewoon bewijs dat de rechter zelf weegt. -/
theorem art161_alles (v : Strafvonnis) : v.kracht = .dwingend ↔ v = ⟨true, true, true, true⟩ := by
  obtain ⟨a, b, c, d⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Art. 161a: een onherroepelijke inbreukbeslissing van de ACM, in een procedure over schade door die inbreuk op het mededingingsrecht (art. 6:193k onder a BW).
`schadeDoor`: de geschonden norm waarvoor schadevergoeding wordt gevorderd. -/
@[artikel "161a"]
def art161a_kracht (onherroepelijk inbreukbeslissingACM : Bool) (schadeDoor : Option BurgerlijkWetboek.GeschondenNorm) : Bewijskracht :=
  if onherroepelijk && inbreukbeslissingACM && schadeDoor.any (·.inbreuk) then .onweerlegbaar else .vrij

/-- **Een ACM-besluit over misleidende reclame bindt de rechter niet, een kartelbesluit wel.** Alleen het mededingingsrecht telt. -/
theorem art161a_reclame (n : BurgerlijkWetboek.GeschondenNorm) : art161a_kracht true true (some .ander) = .vrij ∧ art161a_kracht true true (some .mededingingswet6) = .onweerlegbaar ∧
    (art161a_kracht true true (some n) = .onweerlegbaar ↔ n.inbreuk = true) := by
  refine ⟨rfl, rfl, ?_⟩; cases h : n.inbreuk <;> simp [art161a_kracht, h]

/-- **Een kartelbesluit weegt zwaarder dan een strafvonnis**: alleen tegen het strafvonnis is tegenbewijs mogelijk. -/
theorem art161a_zwaarder (o : Bool) :
    (art161a_kracht true true (some .vweu101)).aangenomen o true = true ∧ (Strafvonnis.kracht ⟨true, true, true, true⟩).aangenomen o true = false :=
  ⟨rfl, rfl⟩

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
