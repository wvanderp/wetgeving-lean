import Wetgeving.Rijk.Grondwet.H01.Proces
import Wetgeving.Rijk.Grondwet.H03.Samenstelling
import Wetgeving.Rijk.Grondwet.H06.RechterlijkeMacht
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.BijkomendeStraffen

/-!
# Het Wetboek van Strafrecht en de Grondwet

Drie bepalingen van de Grondwet gaan rechtstreeks over straffen: geen straf zonder wet (art. 16), geen doodstraf (art. 114) en
verlies van het kiesrecht alleen na een zware veroordeling (art. 54 lid 2). De stellingen rekenen met de artikelen van beide
wetten. Ambtsmisdrijven van ministers en het briefgeheim staan bij `Boek2/Ambtsmisdrijven.lean`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Een straf van art. 9 in de indeling van art. 113 en 114 Grondwet. Alleen gevangenisstraf en hechtenis ontnemen de vrijheid; een
taakstraf beperkt haar. -/
def Straf.grondwettelijk : Straf → Grondwet.Strafsoort
  | .hoofd .gevangenisstraf | .hoofd .hechtenis => .vrijheidsontneming
  | _ => .andere

/-- **Elke straf van art. 9 mag volgens de Grondwet door de rechter worden opgelegd.** De doodstraf staat niet in art. 9; stond zij er wel
in, dan zou art. 114 Grondwet haar verbieden. -/
theorem art9_grondwet114 (s : Straf) (b w : Bool) : Grondwet.art113_114_magOpleggen s.grondwettelijk true b w = true := by
  cases s with
  | hoofd h => cases h <;> rfl
  | bijkomend _ => rfl

/-- Een ander dan de rechter, zoals de officier van justitie, mag binnen Nederland precies de straffen opleggen die de vrijheid niet
ontnemen. -/
theorem art9_zonderRechter (s : Straf) (w : Bool) : Grondwet.art113_114_magOpleggen s.grondwettelijk false false w = true ↔
    s ≠ .hoofd .gevangenisstraf ∧ s ≠ .hoofd .hechtenis := by
  cases s with
  | hoofd h => cases h <;> simp [Straf.grondwettelijk, Grondwet.art113_114_magOpleggen]
  | bijkomend _ => simp [Straf.grondwettelijk, Grondwet.art113_114_magOpleggen]

/-- **Art. 1 lid 1 herhaalt art. 16 Grondwet woordelijk.** Een bepaling die pas na het feit gaat gelden, is voor beide geen grond; een
bepaling zonder wettelijke basis evenmin. -/
theorem art1_grondwet16 (feit : Datum) (b : Grondwet.Strafbepaling)
    (h : Grondwet.bijOfKrachtensDeWet b.grondslag = false ∨ b.looptijd.geldtOp feit = false) :
    art1_lid1_strafbaar (Grondwet.art16_strafbaar feit [b]) = false := by
  cases h <;> simp_all [art1_lid1_strafbaar, Grondwet.art16_strafbaar]

/-- **Wie de rechter uit het kiesrecht mag ontzetten, is ook volgens de Grondwet uitgesloten.** Art. 28 lid 3 eist ten minste een jaar
gevangenisstraf, net als art. 54 lid 2 Grondwet. Zou het wetboek met minder genoegen nemen, dan verloor iemand zijn kiesrecht buiten
de Grondwet om. De duur is hier omgerekend met de maand van dertig dagen (art. 88). -/
theorem art28_grondwet54 (o : Ontzetting) (dagen : Nat) (hr : o.recht = .kiesrecht) (hd : o.gevangenisstraf = some dagen)
    (h : o.mogelijk = true) : Grondwet.art54_lid2_uitgesloten
      { delictAangewezenBij := .wet, onherroepelijk := true, vrijheidsstrafMaanden := dagen / maand 1, ontzetVanKiesrecht := true }
        = true := by
  have hj : jaar 1 ≤ dagen := by
    simp only [Ontzetting.mogelijk, hr, hd, Bool.and_eq_true] at h
    simpa using h.1.2
  have : 12 ≤ dagen / maand 1 := by simp only [jaar, maand] at *; omega
  simp [Grondwet.art54_lid2_uitgesloten, Grondwet.bijDeWet, this]

end Wetgeving.WetboekVanStrafrecht
