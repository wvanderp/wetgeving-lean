import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Samenloop

/-!
# Wetboek van Strafrecht: samenloop tot 1 juli 2026 (art. 57, 58 en 63)

Bron: BWBR0001854, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-01-01>

Tot 1 juli 2026 mocht de straf bij meer misdrijven een derde boven het hoogste maximum uitkomen; nu is dat de helft (Stb. 2026, 20).

Die wet heeft eigen overgangsrecht, art. III:

1. "Deze wet heeft geen gevolgen voor de straf die ten hoogste kan worden opgelegd voor feiten die zijn begaan voor de inwerkingtreding van deze wet."
2. Bij art. 63 (oud) telt na de inwerkingtreding "alleen de straf (…) die is opgelegd voor feiten die zijn begaan voor de inwerkingtreding". Is alleen
   straf opgelegd voor feiten van erna, dan geldt art. 63 (nieuw).

Wat geldt als één rechter tegelijk feiten van voor en na die dag bestraft, zegt art. III niet.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Tot 1 juli 2026, art. 57 lid 2: "niet meer dan een derde boven het hoogste maximum". -/
def cumulatieTot2026 (l : List Nat) : Nat := min l.sum (metDerde (hoogste l))

/-- Tot 1 juli 2026: de langste gevangenisstraf bij meer misdrijven. -/
def gevangenisstrafTot2026 (maxima : List Nat) : Nat := min (cumulatieTot2026 maxima) (art10_maximum (some .samenloopMisdrijven))

/-- De nieuwe regel is voor de verdachte nooit beter. -/
theorem samenloop_nieuwNooitLager (l : List Nat) : gevangenisstrafTot2026 l ≤ art57_gevangenisstraf l := by
  simp only [gevangenisstrafTot2026, cumulatieTot2026, art57_gevangenisstraf, cumulatie, metDerde, metHelft]
  omega

/-- De langste gevangenisstraf voor misdrijven die alle voor of alle na 1 juli 2026 zijn gepleegd (art. III lid 1 van Stb. 2026, 20). -/
def samenloopMaximum (feitenVoorWijziging : Bool) (maxima : List Nat) : Nat :=
  if feitenVoorWijziging then gevangenisstrafTot2026 maxima else art57_gevangenisstraf maxima

/-- **Wie voor 1 juli 2026 meer misdrijven pleegde, houdt de grens van een derde, wanneer hij ook terechtstaat.** Het overgangsrecht van de wet geeft
hetzelfde als de gunstigste regel van art. 1 lid 2, met het strafmaximum als maat. -/
theorem samenloop_overgang (l : List Nat) :
    samenloopMaximum true l = art1_lid2_toepasselijk id (gevangenisstrafTot2026 l) (art57_gevangenisstraf l) true := by
  have := samenloop_nieuwNooitLager l
  simp [samenloopMaximum, art1_lid2_toepasselijk, Nat.not_lt.2 this]

/-- Twee feiten van negen jaar: twaalf jaar volgens het oude recht, dertien en een half volgens het nieuwe. -/
example : gevangenisstrafTot2026 [jaar 9, jaar 9] = jaar 12 ∧ art57_gevangenisstraf [jaar 9, jaar 9] = jaar 13 + maand 6 := by decide

/-! ## Art. 58 (oud) -/

/-- Tot 1 juli 2026, art. 58: gevangenisstraf en hechtenis samen overtreffen de langste "niet meer dan een derde". -/
def ongelijksoortigTot2026 (gevangenisstraf hechtenis : Nat) (maxGevangenisstraf maxHechtenis : Nat) : Bool :=
  decide (gevangenisstraf ≤ maxGevangenisstraf) && decide (hechtenis ≤ maxHechtenis) &&
    decide (gevangenisstraf + hechtenis ≤ metDerde (max maxGevangenisstraf maxHechtenis))

/-- Wat onder het oude art. 58 mocht, mag onder het nieuwe ook. -/
theorem ongelijksoortig_nieuwRuimer (g h mg mh : Nat) (toen : ongelijksoortigTot2026 g h mg mh = true) : art58_toegestaan g h mg mh = true := by
  simp only [ongelijksoortigTot2026, art58_toegestaan, metDerde, metHelft, Bool.and_eq_true, decide_eq_true_eq] at toen ⊢
  have hm : max mg mh / 3 ≤ max mg mh / 2 := by generalize max mg mh = m; omega
  exact ⟨toen.1, decide_eq_true (Nat.le_trans (of_decide_eq_true toen.2) (Nat.add_le_add_left hm _))⟩

/-! ## Art. 63 (oud): eerdere straffen -/

/-- Een eerdere straf, en of zij is opgelegd voor feiten van voor 1 juli 2026. -/
structure EerdereStraf extends EerdereVeroordeling where
  voorOudeFeiten : Bool
  deriving DecidableEq, Repr

/-- Tot 1 juli 2026 telden alle straffen van na het feit mee, bij elkaar opgeteld, ook als zij nog niet onherroepelijk waren: "nadat hem een straf
is opgelegd". Dat optellen is een lezing: de oude tekst zei alleen dat de regels voor gelijktijdig straffen gelden. -/
def meetellendTot2026 (eerder : List EerdereVeroordeling) : Nat := ((eerder.filter (·.feitErvoor)).map (·.opgelegd)).sum

/-- Art. III lid 2: de eerdere straf die telt bij een feit van voor 1 juli 2026. Van de straffen voor oude feiten telt alles, die voor nieuwe feiten
blijven dan buiten beschouwing. Zijn er alleen straffen voor nieuwe feiten, dan geldt het nieuwe art. 63. -/
def meetellendOvergang (eerder : List EerdereStraf) : Nat :=
  if eerder.any (·.voorOudeFeiten) then meetellendTot2026 ((eerder.filter (·.voorOudeFeiten)).map (·.toEerdereVeroordeling))
  else art63_meetellend (eerder.map (·.toEerdereVeroordeling))

/-- **Een oud feit houdt de optelling, maar niet de korting voor een nieuw feit.** Straffen van zes en vier jaar voor oude feiten tellen als tien;
onder de nieuwe regel zou dat zes zijn. Was de straf van zes jaar voor een feit van na 1 juli 2026, dan tellen alleen de vier jaar. -/
theorem meetellendOvergang_verschil :
    meetellendOvergang [⟨{ opgelegd := jaar 6 }, true⟩, ⟨{ opgelegd := jaar 4 }, true⟩] = jaar 10 ∧
    art63_meetellend [{ opgelegd := jaar 6 }, { opgelegd := jaar 4 }] = jaar 6 ∧
    meetellendOvergang [⟨{ opgelegd := jaar 6 }, false⟩, ⟨{ opgelegd := jaar 4 }, true⟩] = jaar 4 := by decide

/-- Alleen een straf voor een nieuw feit: dan telt zij volgens het nieuwe art. 63, dus pas als zij onherroepelijk is. -/
theorem meetellendOvergang_alleenNieuw (v : EerdereVeroordeling) (h : v.onherroepelijk = false) : meetellendOvergang [⟨v, false⟩] = 0 := by
  simp [meetellendOvergang, art63_meetellend, h, hoogste]

end Wetgeving.WetboekVanStrafrecht
