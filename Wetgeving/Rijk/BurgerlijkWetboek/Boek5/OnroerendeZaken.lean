import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.RoerendeZaken

/-!
# Burgerlijk Wetboek Boek 5, titel 3: eigendom van onroerende zaken (art. 5:20 lid 2 en 5:21–5:28)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Wat de eigendom van de grond omvat (art. 5:20 lid 1) staat in `Rechten.lean`. De grens langs water en duin staat in `Oeverlijn.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Netten (art. 5:20 lid 2) -/

/-- Een kabel of leiding in, op of boven andermans grond (art. 5:20 lid 2). -/
@[artikel "5:20" 2]
structure Leidingnet where
  aanlegger : String
  /-- Bestemd voor transport van stoffen, energie of informatie. -/
  voorTransport : Bool := true
  /-- De aanlegger mocht het net hier aanleggen. -/
  bevoegdAangelegd : Bool
  rechtsopvolger : Option String := none
  deriving DecidableEq, Repr

/-- De uitzondering van lid 2 geldt, zodat de wet "anders bepaalt" in de zin van lid 1. -/
@[artikel "5:20" 2]
def Leidingnet.eigenNet (n : Leidingnet) : Bool := n.voorTransport && n.bevoegdAangelegd

/-- Art. 5:20 lid 1 onder e en lid 2: van wie is het net dat duurzaam in de grond ligt? -/
@[artikel "5:20" 1, artikel "5:20" 2]
def Leidingnet.eigenaar (n : Leidingnet) (grondeigenaar : String) : String :=
  if art5_20_lid1_vanGrondeigenaar n.eigenNet (.gebouwOfWerk true false) then grondeigenaar else n.rechtsopvolger.getD n.aanlegger

/-- **Glasvezel in de tuin is van het netwerkbedrijf, maar alleen als dat mocht graven.** Zonder bevoegdheid wordt de kabel van de tuineigenaar. De aanleg is in te schrijven (art. 3:17 lid 1 onder k). -/
theorem art5_20_glasvezel (o : Option String) : Leidingnet.eigenaar { aanlegger := "netbedrijf", bevoegdAangelegd := true, rechtsopvolger := o } "tuin" = o.getD "netbedrijf" ∧
    Leidingnet.eigenaar { aanlegger := "netbedrijf", bevoegdAangelegd := false, rechtsopvolger := o } "tuin" = "tuin" ∧
    InschrijfbaarFeit.aanlegOfVerwijderingNet.inschrijfbaar false = true := ⟨rfl, rfl, rfl⟩

/-! ## Boven en onder de grond, en eroverheen lopen (art. 5:21–5:23) -/

/-- Hoe een ander de ruimte boven of onder de grond gebruikt (art. 5:21). -/
@[artikel "5:21" 1, artikel "5:21" 2, artikel "5:21" 3]
inductive Ruimtegebruik where
  /-- `eigenaarHeeftBelang`: het is niet zo hoog of diep dat de eigenaar geen belang heeft om zich te verzetten. -/
  | bovenOfOnder (eigenaarHeeftBelang : Bool)
  /-- Vliegen valt buiten het artikel (lid 3); `volgensLuchtvaartregels`: wat de luchtvaartwetgeving zegt. -/
  | vliegen (volgensLuchtvaartregels : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:21: mag een ander dit zonder toestemming? In beginsel is de ruimte van de eigenaar (lid 1). -/
@[artikel "5:21" 1, artikel "5:21" 2, artikel "5:21" 3]
def Ruimtegebruik.magAnder : Ruimtegebruik → Bool
  | .bovenOfOnder belang => !belang
  | .vliegen regels => regels

vereist WetLuchtvaart art "5.5" voor Ruimtegebruik.magAnder omdat "art. 5:21 lid 3: de bevoegdheid tot vliegen"

/-- **De metro op dertig meter diepte mag, de hijskraan die over de tuin zwaait niet.** Tegen een vliegtuig helpt geen beroep op belang: daar beslist de luchtvaartwetgeving, ook als het laag overkomt. -/
theorem art5_21_metroEnKraan : (Ruimtegebruik.bovenOfOnder false).magAnder = true ∧ (Ruimtegebruik.bovenOfOnder true).magAnder = false ∧
    ∀ b, (Ruimtegebruik.vliegen b).magAnder = b := ⟨rfl, rfl, fun _ => rfl⟩

/-- Een erf waar iemand overheen wil lopen (art. 5:22). -/
@[artikel "5:22"]
structure Erftoegang where
  afgesloten : Bool := false
  schadeOfHinderMogelijk : Bool := false
  /-- Op duidelijke wijze kenbaar gemaakt dat het verboden is, bijvoorbeeld met een bord. -/
  verbodKenbaar : Bool := false
  /-- "onverminderd hetgeen omtrent openbare wegen is bepaald": wat die regels over dit betreden zeggen (`some true`: het mag). `none`: het erf is geen openbare weg, of die regels zeggen er niets over. -/
  openbareWeg : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 5:22: mag iedereen zich op het erf begeven? De regels over openbare wegen gaan voor, of zij het betreden nu toestaan of verbieden. -/
@[artikel "5:22"]
def Erftoegang.magBetreden (e : Erftoegang) : Bool := e.openbareWeg.getD !(e.afgesloten || e.schadeOfHinderMogelijk || e.verbodKenbaar)

/-- Art. 5:48: de eigenaar mag zijn erf afsluiten. Dat is gebruik van zijn eigendom, dus het mag niet strijden met rechten van anderen (art. 5:1 lid 2). `rechtVanWegVanAnder`: een ander heeft een erfdienstbaarheid van weg of een noodweg; `dieKanErdoor`: hij kan zijn weg ondanks de afsluiting blijven gebruiken, bijvoorbeeld met een sleutel; `overig`: de andere grenzen van art. 5:1 lid 2, zoals een wettelijk voorschrift dat het hek verbiedt. -/
@[artikel "5:48"]
def art5_48_magAfsluiten (rechtVanWegVanAnder dieKanErdoor : Bool) (overig : Eigenaarsgebruik := {}) : Bool := Eigenaarsgebruik.vrij { overig with strijdMetRechtVanAnder := overig.strijdMetRechtVanAnder || (rechtVanWegVanAnder && !dieKanErdoor) }

/-- **Een recht van weg verbiedt geen hek, alleen een hek waar de buurman niet door kan.** Heeft niemand een recht van weg, dan mag de eigenaar het erf afsluiten, tenzij een ander recht, een wettelijk voorschrift of ongeschreven recht in de weg staat. Een afgesloten erf blijft voor alle anderen dicht. -/
theorem art5_48_poort (b : Bool) : art5_48_magAfsluiten true true = true ∧ art5_48_magAfsluiten true false = false ∧ art5_48_magAfsluiten false b = true ∧ Erftoegang.magBetreden { afgesloten := true } = false ∧
    [Eigenaarsgebruik.mk true false false false, ⟨false, true, false, false⟩, ⟨false, false, true, false⟩, ⟨false, false, false, true⟩].any (fun g => art5_48_magAfsluiten true true g) = false := by cases b <;> decide

/-- **Wie zijn weiland open laat, moet wandelaars dulden zolang hij er geen schade of hinder van kan ondervinden.** De schade hoeft er nog niet te zijn. Een hek of een bord is genoeg om dat te veranderen, maar niet voor een openbare weg: daar beslissen de regels over openbare wegen, die het betreden ook kunnen verbieden. -/
theorem art5_22_weiland : Erftoegang.magBetreden {} = true ∧ Erftoegang.magBetreden { verbodKenbaar := true } = false ∧ Erftoegang.magBetreden { afgesloten := true } = false ∧ Erftoegang.magBetreden { schadeOfHinderMogelijk := true } = false ∧
    (∀ (e : Erftoegang) (b : Bool), e.openbareWeg = some b → e.magBetreden = b) := by
  refine ⟨rfl, rfl, rfl, rfl, fun e b h => by simp [Erftoegang.magBetreden, h]⟩

/-- Een voorwerp of dier dat op andermans grond terechtkwam (art. 5:23). -/
@[artikel "5:23" 1]
def art5_23_moetToestaan (opzetOfGroveNalatigheid verzocht : Bool) : Bool := verzocht && !opzetOfGroveNalatigheid

/-- Art. 5:23 lid 2: de schade door het zoeken en weghalen moet worden vergoed. Tot die tijd heeft de grondeigenaar een retentierecht op het voorwerp of dier. De eigenaar daarvan is zelf de schuldenaar (`Afgifteiser.schuldenaar`). -/
@[artikel "5:23" 2]
def art5_23_retentie (schade betaald : Nat) (op : Dag) : Retentie := { openstaand := schade - betaald, vorderingOntstaan := op, inMachtSinds := op }

/-- **De buurman moet de bal laten halen, maar mag hem houden tot de vertrapte tulpen zijn betaald.** Zonder schade is er niets om de bal voor vast te houden. Ook wie de bal daarna van de eigenaar koopt, moet wachten. -/
theorem art5_23_bal (d e : Dag) (n : Nat) (h : d < e) : art5_23_moetToestaan false true = true ∧ art5_23_moetToestaan true true = false ∧
    art5_2_kanOpeisen true (.retentierecht (art5_23_retentie (n + 1) 0 d) .schuldenaar) = false ∧ art5_2_kanOpeisen true (.retentierecht (art5_23_retentie (n + 1) 0 d) (.rechthebbende e)) = false ∧ art5_2_kanOpeisen true (.retentierecht (art5_23_retentie n n d) .schuldenaar) = true := by
  simp [art5_23_moetToestaan, art5_23_retentie, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, h]

/-! ## Grond van de Staat en van openbare lichamen (art. 5:24–5:28) -/

/-- Art. 5:24: een onroerende zaak zonder andere eigenaar behoort aan de Staat. -/
@[artikel "5:24"]
def art5_24_vanStaat (o : Object) (andereEigenaar : Bool) : Bool := art3_3_onroerend o && !andereEigenaar

/-- **Grond kan niet worden toegeëigend.** Een zaak van niemand is óf van de Staat (onroerend) óf voor wie haar pakt (roerend), nooit allebei en nooit geen van beide. -/
theorem art5_24_nietToeTeEigenen (o : Object) (h : art3_2_zaak o = true) (los : Bool) :
    art5_24_vanStaat o false = !art5_4_verkrijgt o true (.inbezitneming true false los) := by
  have hz : art3_2a_zaakbepalingenGelden o = true := by simp_all [art3_2_zaak, art3_2a_zaakbepalingenGelden]
  simp [art5_24_vanStaat, art5_4_verkrijgt, Object.roerendOfDier, hz, Bezitsverkrijging.geslaagd]

/-- Wie het onderhoud van een vaarwater of openbare zaak doet, bezien vanuit één openbaar lichaam (art. 5:27 lid 2 en 5:28). -/
@[artikel "5:27" 2, artikel "5:28" 1, artikel "5:28" 2]
structure OpenbaarOnderhoud where
  /-- Dit lichaam onderhoudt nu. -/
  onderhoudt : Bool
  /-- Het nam het onderhoud over van de Staat. -/
  overgenomenVanStaat : Bool := false
  /-- Het onderhield vroeger, en de Staat of een ander openbaar lichaam nam het over. -/
  onderhieldEnOvergenomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:27: werkt het vermoeden dat de grond onder een openbaar vaarwater van de Staat is, tegenover dit lichaam? -/
@[artikel "5:27" 1, artikel "5:27" 2]
def art5_27_vermoedenStaatWerktTegen (o : OpenbaarOnderhoud) : Bool := !((o.onderhoudt && !o.overgenomenVanStaat) || o.onderhieldEnOvergenomen)

/-- Art. 5:28: werkt het vermoeden dat een openbare onroerende zaak van het openbare lichaam is dat haar onderhoudt, tegenover `wederpartij`? Lid 2 zegt "hem aan wie het onderhoud is overgenomen"; gelezen als "van wie" (`overgenomenVan`). Dat kan de Staat zijn, maar ook een gemeente of een particulier. Voor stranden geldt het
artikel niet. -/
@[artikel "5:28" 1, artikel "5:28" 2]
def art5_28_vermoedenWerktTegen (onderhoudt strand : Bool) (overgenomenVan : Option String) (wederpartij : String) : Bool := onderhoudt && !strand && overgenomenVan != some wederpartij

/-- **Nam de provincie een weg over van een gemeente, dan wordt zij tegenover ieder ander vermoed eigenaar te zijn, maar niet tegenover die gemeente.** Zonder onderhoud is er geen vermoeden, en op het strand ook niet. -/
theorem art5_28_provincie (w : String) (v : Option String) : art5_28_vermoedenWerktTegen true false (some "gemeente") "gemeente" = false ∧ art5_28_vermoedenWerktTegen true false (some "gemeente") "Staat" = true ∧ art5_28_vermoedenWerktTegen true false none w = true ∧
    art5_28_vermoedenWerktTegen false false v w = false ∧ art5_28_vermoedenWerktTegen true true v w = false := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩ <;> simp [art5_28_vermoedenWerktTegen]

/-- Art. 5:28 tegenover de Staat, met dezelfde onderhoudsgeschiedenis als bij art. 5:27. -/
@[artikel "5:28" 1, artikel "5:28" 2]
def art5_28_vermoedenLichaamWerktTegenStaat (o : OpenbaarOnderhoud) (strand : Bool) : Bool := art5_28_vermoedenWerktTegen o.onderhoudt strand (if o.overgenomenVanStaat then some "Staat" else none) "Staat"

/-- **Bij een vaarwater werkt tussen de Staat en een openbaar lichaam nooit meer dan een van de twee vermoedens, en precies één als het lichaam niet een vroegere onderhouder is van wie het onderhoud is overgenomen**: het onderhoud beslist, en wie het van de Staat overnam wint er geen eigendom mee. Voor stranden vervalt het vermoeden van art. 5:28 altijd. -/
theorem art5_27_en_28 (o : OpenbaarOnderhoud) : (art5_28_vermoedenLichaamWerktTegenStaat o false && art5_27_vermoedenStaatWerktTegen o) = false ∧
    (o.onderhieldEnOvergenomen = false → art5_28_vermoedenLichaamWerktTegenStaat o false = !art5_27_vermoedenStaatWerktTegen o) ∧ art5_28_vermoedenLichaamWerktTegenStaat o true = false := by
  obtain ⟨a, b, c⟩ := o; cases a <;> cases b <;> cases c <;> decide

/-- **Een gemeente die het kanaal vroeger onderhield en dat aan de Staat verloor, hoeft het vermoeden van de Staat niet te weerleggen, maar heeft er zelf ook geen** (art. 5:27 lid 2 onder b). Een lichaam dat nooit onderhield, heeft dat vermoeden wel tegen zich. -/
theorem art5_27_vroegerOnderhoud : let vroeger : OpenbaarOnderhoud := { onderhoudt := false, onderhieldEnOvergenomen := true }
    art5_27_vermoedenStaatWerktTegen vroeger = false ∧ art5_28_vermoedenLichaamWerktTegenStaat vroeger false = false ∧ art5_27_vermoedenStaatWerktTegen { onderhoudt := false } = true ∧
    art5_27_vermoedenStaatWerktTegen { onderhoudt := true, overgenomenVanStaat := true } = true := by decide

/-- Gebieden waarvoor de wet zelf de Staat aanwijst (art. 5:25–5:27). -/
@[artikel "5:25", artikel "5:26", artikel "5:27" 1]
inductive Staatsgebied where
  /-- Art. 5:25: de bodem van de territoriale zee en de Waddenzee. -/
  | zeebodem
  /-- Art. 5:26: het strand tot aan de duinvoet. -/
  | strand
  /-- Art. 5:27: de grond onder openbaar vaarwater, tegenover iemand met deze onderhoudsgeschiedenis; `none`: geen openbaar lichaam. -/
  | vaarwater (tegenover : Option OpenbaarOnderhoud)
  deriving DecidableEq, Repr

/-- Art. 5:25–5:27: geldt de Staat als eigenaar? Bij de zeebodem staat dat vast, bij strand en vaarwater is het een vermoeden dat wijkt voor bewijs van het tegendeel (`bewezenAnder`). -/
@[artikel "5:25", artikel "5:26", artikel "5:27" 1, artikel "5:27" 2]
def Staatsgebied.geldtAlsVanStaat (g : Staatsgebied) (bewezenAnder : Bool) : Bool := match g with
  | .zeebodem => true
  | .strand => !bewezenAnder
  | .vaarwater t => !bewezenAnder && t.all art5_27_vermoedenStaatWerktTegen

/-- **Een badplaats kan bewijzen dat het strand van haar is; de zeebodem kan nooit van een ander zijn.** Een gemeente die een haven zelf onderhoudt, hoeft voor de haven niets te bewijzen. -/
theorem art5_26_badplaats : Staatsgebied.strand.geldtAlsVanStaat true = false ∧ Staatsgebied.strand.geldtAlsVanStaat false = true ∧ Staatsgebied.zeebodem.geldtAlsVanStaat true = true ∧
    (Staatsgebied.vaarwater (some { onderhoudt := true })).geldtAlsVanStaat false = false ∧ (Staatsgebied.vaarwater none).geldtAlsVanStaat false = true := by decide

end Wetgeving.BurgerlijkWetboek
