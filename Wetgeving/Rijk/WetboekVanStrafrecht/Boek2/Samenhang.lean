import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Ambtsmisdrijven
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Begunstiging
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Scheepvaart
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Valsheid
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Zeden

/-!
# Wetboek van Strafrecht, Boek 2: de titels naast elkaar

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

De lijst `boek2_bepalingen` maakt het mogelijk iets over het hele boek te zeggen: over de verhouding tussen vrijheidsstraf en
geldboete, over de verjaring en over de verwijzingen in art. 83. Zij bevat wat nu geldt; wat pas op 1 april 2027 ingaat, staat in `Vanaf2027.lean`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- De titels van Boek 2 met hun strafbepalingen. Bepalingen die alleen een straf verhogen, staan er niet bij. -/
def boek2_titels : List (TitelBoek2 × List Strafbepaling) :=
  [(.I, titelI), (.II, titelII), (.III, titelIII), (.IV, titelIV), (.V, titelV), (.VII, titelVII), (.VIII, titelVIII),
   (.IX, titelIX), (.X, titelX), (.XI, titelXI), (.XII, titelXII), (.XIII, titelXIII), (.XIV, titelXIV_bepalingen),
   (.XV, titelXV), (.XVI, titelXVI), (.XVII, titelXVII), (.XVIII, titelXVIII), (.XIX, titelXIX), (.XIXA, titelXIXA),
   (.XX, titelXX), (.XXI, titelXXI), (.XXII, titelXXII), (.XXIII, titelXXIII), (.XXIV, titelXXIV), (.XXV, titelXXV),
   (.XXVI, titelXXVI), (.XXVII, titelXXVII), (.XXVIII, titelXXVIII), (.XXIX, titelXXIX), (.XXX, titelXXX),
   (.XXXA, titelXXXA), (.XXXI, titelXXXI)]

/-- Alle strafbepalingen van Boek 2. -/
def boek2_bepalingen : List Strafbepaling := boek2_titels.flatMap (·.2)

/-- Elke strafbepaling staat in de titel waaronder ze hier is ingedeeld. -/
theorem boek2_ingedeeld : boek2_titels.all (fun (t, l) => l.all fun b => t.artikelen.bevat b.plaats.artikel) = true := by
  decide +kernel

/-- **Boven zes jaar gevangenisstraf hoort altijd een boete van de vijfde categorie.** De enige afwijking is art. 131 lid 2, dat zelf
geen boete noemt maar de vrijheidsstraf van lid 1 verhoogt. Tot en met zes jaar loopt het uiteen: op het gewone zes jaar staat
24 keer een lagere categorie, en bij straffen tot een jaar soms juist de vijfde. -/
theorem boete_bijLangeStraf :
    ((boek2_bepalingen.filter fun b => decide (jaar 6 < b.gevangenis) && b.straf.geldboete != .categorie .vijfde).map (·.plaats)) =
      [{ artikel := sr!"131", lid := 2 }] ∧
    (boek2_bepalingen.filter fun b => b.gevangenis == jaar 6 && b.straf.geldboete != .categorie .vijfde).length = 24 ∧
    (boek2_bepalingen.filter fun b => decide (b.gevangenis ≤ jaar 1) && b.straf.geldboete == .categorie .vijfde).length = 16 := by
  decide +kernel

/-- **Eén misdrijf kent geen vrijheidsstraf en één geen geldboete.** Art. 378 (een edelmetalen voorwerp natrekken) stelt alleen een
boete, art. 348 (goed aan een pandrecht onttrekken) alleen gevangenisstraf. -/
theorem boek2_uitzonderingen :
    (boek2_bepalingen.filter fun b => b.straf.gevangenisstraf == none && b.straf.hechtenis == none) = [art378] ∧
    (boek2_bepalingen.filter fun b => b.straf.geldboete == .geen) = [art348 1, art348 2] := by decide +kernel

/-- **Voorbereiding is strafbaar bij precies die misdrijven die twintig jaar of nooit verjaren.** Art. 46 en art. 70 leggen de grens
allebei bij acht jaar. -/
theorem voorbereiding_verjaring : boek2_bepalingen.all (fun b =>
    b.voorbereidingStrafbaar == (b.verjaring == none || b.verjaring == some 20)) = true := by decide +kernel

/-- **Samenspanning tot een aanslag verjaart na twintig jaar, een aanslag met levenslang nooit.** De bepalingen die uit zichzelf terroristisch zijn
(art. 83 onder 2° en 3°) en toch verjaren, zijn samenspanning en voorbereiding (ten hoogste tien jaar) en bedreiging met een
terroristisch misdrijf (art. 285 lid 3, ten hoogste zes jaar). -/
theorem terrorisme_verjaring :
    ((boek2_bepalingen.filter fun b => (art83_2 b.plaats || art83_3 b.plaats) && b.verjaring != none).map
      fun b => (b.plaats.artikel, b.verjaring)).eraseDups =
      [(sr!"114b", some 20), (sr!"120b", some 20), (sr!"176b", some 20), (sr!"282c", some 20), (sr!"285", some 12),
       (sr!"289a", some 20), (sr!"304b", some 20), (sr!"415b", some 20)] := by decide +kernel

/-- **Art. 83 onder 1° bevat, op samenspanning na, alleen misdrijven waarop al levenslang staat.** Voor lichtere misdrijven maakt niet
art. 83 onder 1° maar een eigen verzwaringsartikel (onder 2°) het feit terroristisch. Alleen art. 96 en 122 wijken af. -/
theorem art83_1_levenslang :
    (boek2_bepalingen.filter fun b => art83_1 b.plaats && !b.straf.levenslang).map (·.plaats.artikel) =
      [sr!"96", sr!"96", sr!"122", sr!"122"] := by decide +kernel

/-- **Negen andere bepalingen kennen ook levenslang, maar staan niet in art. 83.** Naast hulp aan de vijand zijn dat seksuele misdrijven met de
dood als gevolg, dodelijke mensenhandel, gijzeling en kaping, en doodslag bij een ander misdrijf. Bij kaping komt de terroristische variant langs art. 415a. -/
theorem levenslang_buiten83 : (boek2_bepalingen.filter fun b =>
      b.straf.levenslang && !(art83_1 b.plaats || art83_2 b.plaats || art83_3 b.plaats)).map (·.plaats.artikel) =
    [sr!"97", sr!"97a", sr!"98a", sr!"102", sr!"254", sr!"273f", sr!"282a", sr!"288", sr!"385a"] := by decide +kernel

/-- **Voor een buitenlandse mogendheid komt er overal precies een derde bij, nergens afgeknot.** Dat geldt voor negenentwintig strafbepalingen in
tien artikelen. -/
theorem mogendheid_derde :
    let l := boek2_bepalingen.filter fun b => (mogendheidslid b.plaats.artikel).isSome
    l.length = 29 ∧ l.all (fun b => 3 * (b.voorMogendheid true).gevangenis == 4 * b.gevangenis) = true := by decide +kernel

/-- **Aftappen voor een vreemde staat kost niets extra.** De verhoging staat bij inbreken in een computer (138ab), niet bij aftappen (139c),
afluisteren (139a en 139b), het openen van post (273a en 201) of het platleggen van een computer met gevaar voor anderen (161sexies). Daar moet art. 98d
het werk doen. -/
theorem mogendheid_zonderAftappen : ([art139a, art139b, art139c, art139d_lid1, art201, art273a, art161sexies_onder1].all fun b =>
    b.voorMogendheid true == b) = true ∧ (art138ab_lid1.voorMogendheid true).gevangenis > art138ab_lid1.gevangenis := by decide

/-- **Negen misdrijven kregen op 1 januari 2026 een hogere boete, en daarmee ook de ruime ontneming.** Art. 36e lid 3 geldt alleen bij een boete van
de vijfde categorie. -/
theorem vijfdeCategorie_ontneming :
    ([art132_lid1, art198_lid1, art207_lid1, art272, art285_lid1, art285d_lid1, art311_lid1 1, art420bis1, art420quater1].all fun b =>
      art36e_mogelijk true true .misdrijf b.straf (.aannemelijk true)) = true := by decide

end Wetgeving.WetboekVanStrafrecht
